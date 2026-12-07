module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2405_13914.SprinklingCoupling

/-!
# Non-Concentration of the Maximum Triangle-Matching Size

This module formalizes Section 7 of `arXiv:2405.13914v2`, combining the multi-step Heckel planted
triangle coupling (`HeckelCoupling.lean`) and the edge-sprinkling coupling
(`SprinklingCoupling.lean`) to prove that `maxTriangleMatchingSize` on `G(Fin n, q n)` fails to
concentrate on intervals of length `O(n ^ (3 / 2) * q(n) ^ (3 / 2))` infinitely often for smooth
probability sequences `n⁻¹ log n ≪ q(n) ≪ n ^ (-2 / 3)` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2405.13914».eventually_stepAlpha_nextVertCount_le`: asymptotic control
  `stepAlpha ε q (nextVertCount ε q n) ≤ 4 * stepAlpha ε q n` for smooth `q`.
- `Papers.«arxiv-2405.13914».sub_ge_of_couplings_and_concentration`,
  `Papers.«arxiv-2405.13914».eventually_sub_ge_of_interval_concentration`: linear lower drift
  `a_{n'} - a_n ≥ (1/3 - 5ε)(n' - n)` under interval concentration via `G(Fin n', q n)`.
- `Papers.«arxiv-2405.13914».frequently_not_concentrated_maxTriangleMatchingSize`: interval
  non-concentration of `maxTriangleMatchingSize` for closed intervals `[a, b]`.
- `Papers.«arxiv-2405.13914».frequently_not_concentrated_maxTriangleMatchingSize_of_diam_le`:
  corollary for arbitrary bounded sets `S ⊆ ℝ` of diameter at most `ε² n^{3/2} q(n)^{3/2}`.
- `Papers.«arxiv-2405.13914».frequently_not_concentrated_witnessProb`: joint non-vacuity check on
  `witnessProb` (`q(n) = n ^ (-4 / 5)`).

## Source correspondence

- Section 2 (`\label{main2'}`): `frequently_not_concentrated_maxTriangleMatchingSize`,
  `frequently_not_concentrated_maxTriangleMatchingSize_of_diam_le`.
- Section 7 (`\label{section6}`, `\label{lem:s(n)ands(n')}`):
  `eventually_stepAlpha_nextVertCount_le`, `sub_ge_of_couplings_and_concentration`,
  `eventually_sub_ge_of_interval_concentration`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph TauCeti unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Step-size stability and marginal bounds under discrete couplings -/

/-- For smooth `q` in the regime `n⁻¹ log n = o(q n)` and `q n = o(n ^ (-2 / 3))` and any `ε > 0`,
eventually `stepAlpha ε q (nextVertCount ε q n) ≤ 4 * stepAlpha ε q n`. -/
theorem eventually_stepAlpha_nextVertCount_le {q : ℕ → unitInterval}
    (hsmooth : IsSmoothProb q)
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, stepAlpha ε q (nextVertCount ε q n) ≤ 4 * stepAlpha ε q n := by
  have hstep_o := (stepAlpha_isLittleO_natCast ε hq_hi).bound (by norm_num : (0 : ℝ) < 1 / 5)
  have hrat := (tendsto_div_nextVertCount_one_of_isSmoothProb hsmooth hq_lo ε).eventually
    (Iio_mem_nhds (by norm_num : (1 : ℝ) < 6 / 5))
  have hlo := eventually_two_mul_le_stepAlpha hε hq_lo
  have hnq_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * (q n : ℝ) :=
    (tendsto_natCast_mul_atTop_of_inv_mul_log_isLittleO hq_lo).eventually_ge_atTop 1
  filter_upwards [hstep_o, hrat, hlo, hnq_pos, eventually_ge_atTop 1]
    with n hstep hqr hstep_lo hnq1 hn1
  let n' := nextVertCount ε q n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hqn_pos : 0 < (q n : ℝ) := by nlinarith [(q n).2.1]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hstep
  have hn'_le : (n' : ℝ) ≤ (6 / 5) * (n : ℝ) := by
    have heq : (n' : ℝ) = (n : ℝ) + (stepAlpha ε q n : ℝ) := by
      dsimp only [n']; rw [nextVertCount_def, Nat.cast_add]
    linarith
  have hqn'_le : (q n' : ℝ) ≤ (6 / 5) * (q n : ℝ) := by
    have hm := mul_le_mul_of_nonneg_right (le_of_lt hqr) hqn_pos.le
    rwa [div_mul_cancel₀ _ hqn_pos.ne'] at hm
  have hprod_le : (n' : ℝ) * (q n' : ℝ) ≤ ((4 : ℝ) / 3) ^ 2 * ((n : ℝ) * (q n : ℝ)) := by
    calc
      (n' : ℝ) * (q n' : ℝ)
        ≤ ((6 / 5) * (n : ℝ)) * ((6 / 5) * (q n : ℝ)) :=
          mul_le_mul hn'_le hqn'_le (q n').2.1 (by positivity)
      _ = (36 / 25) * ((n : ℝ) * (q n : ℝ)) := by ring
      _ ≤ ((4 : ℝ) / 3) ^ 2 * ((n : ℝ) * (q n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hrpow_le : (n' : ℝ) ^ ((3 : ℝ) / 2) * (q n' : ℝ) ^ ((3 : ℝ) / 2) ≤
      (64 / 27) * ((n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have hp := rpow_le_rpow (mul_nonneg (Nat.cast_nonneg n') (q n').2.1) hprod_le
      (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [mul_rpow (Nat.cast_nonneg n') (q n').2.1, mul_rpow (by positivity) (by positivity),
      mul_rpow hn_pos.le hqn_pos.le, ← rpow_natCast ((4 : ℝ) / 3),
      ← rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 3),
      show ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast] at hp
    exact hp.trans_eq (by ring)
  have hreal_le : (stepAlpha ε q n' : ℝ) ≤ 4 * (stepAlpha ε q n : ℝ) := by
    calc
      (stepAlpha ε q n' : ℝ)
        ≤ 3 * ε * ((n' : ℝ) ^ ((3 : ℝ) / 2) * (q n' : ℝ) ^ ((3 : ℝ) / 2)) := by
          linarith [stepAlpha_le_three_mul hε.le q n']
      _ ≤ 3 * ε * ((64 / 27) * ((n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ ≤ 4 * (2 * ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2)) := by
          have hpos : 0 < ε * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) :=
            mul_pos (mul_pos hε (rpow_pos_of_pos hn_pos _)) (rpow_pos_of_pos hqn_pos _)
          linarith
      _ ≤ 4 * (stepAlpha ε q n : ℝ) := mul_le_mul_of_nonneg_left hstep_lo.2 (by norm_num)
  exact_mod_cast hreal_le

private lemma measureReal_right_ge_of_isCoupling {X Y : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] {γ : Measure (X × Y)}
    (hγ : IsCoupling γ μ ν) {A : Set X} {R : X → Y → Prop} {B : Set Y}
    (himp : ∀ x ∈ A, ∀ y, R x y → y ∈ B) :
    μ.real A + γ.real {p | R p.1 p.2} - 1 ≤ ν.real B := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [← hγ.measure_univ_prod .univ, Set.univ_prod_univ, measure_univ]⟩
  have hsub : (Prod.snd ⁻¹' B : Set (X × Y))ᶜ ⊆ Prod.fst ⁻¹' Aᶜ ∪ {p | ¬ R p.1 p.2} :=
    fun p hp ↦ by
      by_cases hx : p.1 ∈ A
      · exact Or.inr fun hr ↦ hp (himp p.1 hx p.2 hr)
      · exact Or.inl hx
  have hub : γ.real (Prod.snd ⁻¹' B)ᶜ ≤ γ.real (Prod.fst ⁻¹' Aᶜ) + γ.real {p | ¬ R p.1 p.2} :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have hsnd : γ.real (Prod.snd ⁻¹' B)ᶜ = 1 - ν.real B := by
    have hp : (Prod.snd ⁻¹' B : Set (X × Y)) = Set.univ ×ˢ B := by ext ⟨_, _⟩; simp
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete, measureReal_def, hp,
      hγ.measure_univ_prod MeasurableSet.of_discrete, ← measureReal_def]
  have hfst : γ.real (Prod.fst ⁻¹' Aᶜ) = 1 - μ.real A := by
    have hp : (Prod.fst ⁻¹' Aᶜ : Set (X × Y)) = Aᶜ ×ˢ Set.univ := by ext ⟨_, _⟩; simp
    rw [measureReal_def, hp, hγ.measure_prod_univ MeasurableSet.of_discrete,
      ← measureReal_def, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  have hR : γ.real {p : X × Y | ¬ R p.1 p.2} = 1 - γ.real {p | R p.1 p.2} := by
    have hc : ({p : X × Y | R p.1 p.2})ᶜ = {p | ¬ R p.1 p.2} := by ext; simp
    rw [← hc, probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  linarith

private lemma measureReal_left_ge_of_isCoupling {X Y : Type*} [Finite X] [Finite Y]
    [MeasurableSpace X] [MeasurableSpace Y] [DiscreteMeasurableSpace X] [DiscreteMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] {γ : Measure (X × Y)}
    (hγ : IsCoupling γ μ ν) {C : Set Y} {R : X → Y → Prop} {B : Set X}
    (himp : ∀ x, ∀ y ∈ C, R x y → x ∈ B) :
    ν.real C + γ.real {p | R p.1 p.2} - 1 ≤ μ.real B := by
  have _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [← hγ.measure_univ_prod .univ, Set.univ_prod_univ, measure_univ]⟩
  have h := measureReal_right_ge_of_isCoupling hγ.swap (A := C) (R := fun y x ↦ R x y) (B := B)
    (fun y hy x hr ↦ himp x y hy hr)
  have hswap_eq : (γ.map Prod.swap).real {p : Y × X | R p.2 p.1} = γ.real {p | R p.1 p.2} := by
    rw [map_measureReal_apply measurable_swap MeasurableSet.of_discrete]
    congr 1
  rwa [hswap_eq] at h

/-! ### 2. Linear lower drift under interval concentration -/

/-- **Pointwise linear drift bound**: for `0 < ε < 1 / 6`, if `s(n, q(n))`
concentrates on `[a, b]` with probability at least `1 - ε`, `s(n', q(n'))` concentrates on
`[a', b']` of width `b' - a' ≤ 4 * ε * stepAlpha ε q n` with probability at least `1 - ε`, and the
Heckel and sprinkling couplings hold at `n`, then
`(1 / 3 - 5 * ε) * ((nextVertCount ε q n : ℝ) - (n : ℝ)) ≤ a' - a`. -/
theorem sub_ge_of_couplings_and_concentration {q : ℕ → unitInterval} {ε : ℝ}
    (hε_lt : ε < 1 / 6) {n : ℕ} {a b a' b' : ℝ}
    (hconc_n : 1 - ε ≤
      (G(Fin n, q n)).real {G | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a b})
    (hb_n' : b' - a' ≤ 4 * ε * (stepAlpha ε q n : ℝ))
    (hconc_n' : 1 - ε ≤
      (G(Fin (nextVertCount ε q n), q (nextVertCount ε q n))).real
        {G | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a' b'})
    {γ₁ : Measure (SimpleGraph (Fin n) × SimpleGraph (Fin (nextVertCount ε q n)))}
    (hγ₁ : IsCoupling γ₁ G(Fin n, q n) G(Fin (nextVertCount ε q n), q n))
    (hprob₁ : (1 / 2 : ℝ) ≤
      γ₁.real {p | maxTriangleMatchingSize p.1 + stepAlpha ε q n / 3 ≤
        maxTriangleMatchingSize p.2})
    {γ₂ : Measure (SimpleGraph (Fin (nextVertCount ε q n)) ×
      SimpleGraph (Fin (nextVertCount ε q n)))}
    (hγ₂ : IsCoupling γ₂ G(Fin (nextVertCount ε q n), q n)
      G(Fin (nextVertCount ε q n), q (nextVertCount ε q n)))
    (hprob₂ : 1 - ε ≤
      γ₂.real {p | (maxTriangleMatchingSize p.1 : ℝ) ≤
        (maxTriangleMatchingSize p.2 : ℝ) + ε * (stepAlpha ε q n : ℝ)}) :
    (1 / 3 - 5 * ε) * ((nextVertCount ε q n : ℝ) - (n : ℝ)) ≤ a' - a := by
  let n' := nextVertCount ε q n
  let α : ℝ := (stepAlpha ε q n : ℝ)
  have hdiv3 : ((stepAlpha ε q n / 3 : ℕ) : ℝ) = α / 3 := by
    have h3 : 3 * ((stepAlpha ε q n / 3 : ℕ) : ℝ) = α := by
      dsimp only [α]; exact_mod_cast three_mul_stepAlpha_div_three ε q n
    linarith
  let E₁ : Set (SimpleGraph (Fin n')) := {G | a + α / 3 ≤ (maxTriangleMatchingSize G : ℝ)}
  let E₂ : Set (SimpleGraph (Fin n')) := {G | (maxTriangleMatchingSize G : ℝ) ≤ a' + 5 * ε * α}
  have hE₁ : 1 / 2 - ε ≤ (G(Fin n', q n)).real E₁ := by
    have h := measureReal_right_ge_of_isCoupling hγ₁
      (A := {G | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a b})
      (R := fun G₁ G₂ ↦ maxTriangleMatchingSize G₁ + stepAlpha ε q n / 3 ≤
        maxTriangleMatchingSize G₂)
      (B := E₁) fun G₁ hG₁ G₂ hr ↦ by
        have hcast : (maxTriangleMatchingSize G₁ : ℝ) + ((stepAlpha ε q n / 3 : ℕ) : ℝ) ≤
            (maxTriangleMatchingSize G₂ : ℝ) := by exact_mod_cast hr
        dsimp only [E₁]; rw [Set.mem_ofPred_eq]; linarith [hG₁.1, hdiv3]
    linarith
  have hE₂ : 1 - 2 * ε ≤ (G(Fin n', q n)).real E₂ := by
    have h := measureReal_left_ge_of_isCoupling hγ₂
      (C := {G | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a' b'})
      (R := fun G₁ G₂ ↦ (maxTriangleMatchingSize G₁ : ℝ) ≤
        (maxTriangleMatchingSize G₂ : ℝ) + ε * α)
      (B := E₂) fun G₁ G₂ hG₂ hr ↦ by
        dsimp only [E₂]; rw [Set.mem_ofPred_eq]; linarith [hG₂.2, hb_n']
    linarith
  have hnonempty : (E₁ ∩ E₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_iff_inter_eq_empty.mpr hemp
    have hunion := measureReal_union (μ := G(Fin n', q n)) hdisj MeasurableSet.of_discrete
    have hle1 : (G(Fin n', q n)).real (E₁ ∪ E₂) ≤ 1 := measureReal_le_one
    linarith
  obtain ⟨G₀, hG₀₁, hG₀₂⟩ := hnonempty
  have hlo : a + α / 3 ≤ (maxTriangleMatchingSize G₀ : ℝ) := hG₀₁
  have hhi : (maxTriangleMatchingSize G₀ : ℝ) ≤ a' + 5 * ε * α := hG₀₂
  have hdiff : (nextVertCount ε q n : ℝ) - (n : ℝ) = α := by
    dsimp only [α]; rw [nextVertCount_def, Nat.cast_add]; ring
  rw [hdiff]; linarith

/-- **Asymptotic linear drift**: if `IsSmoothProb q`, `n⁻¹ log n = o(q n)`,
`q n = o(n ^ (-2 / 3))`, `0 < ε < 1 / 6`, and eventually `s(n, q(n)) ∈ [a n, b n]` with width
`b n - a n ≤ ε * stepAlpha ε q n` and probability at least `1 - ε`, then eventually
`(1 / 3 - 5 * ε) * ((nextVertCount ε q n : ℝ) - (n : ℝ)) ≤ a (nextVertCount ε q n) - a n`. -/
theorem eventually_sub_ge_of_interval_concentration {q : ℕ → unitInterval}
    (hsmooth : IsSmoothProb q)
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1 / 6) {a b : ℕ → ℝ}
    (hlen : ∀ᶠ n : ℕ in atTop, b n - a n ≤ ε * (stepAlpha ε q n : ℝ))
    (hconc : ∀ᶠ n : ℕ in atTop,
      1 - ε ≤ (G(Fin n, q n)).real {G | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc (a n) (b n)}) :
    ∀ᶠ n : ℕ in atTop,
      (1 / 3 - 5 * ε) * ((nextVertCount ε q n : ℝ) - (n : ℝ)) ≤
        a (nextVertCount ε q n) - a n := by
  have hnext_top : Tendsto (nextVertCount ε q) atTop atTop :=
    tendsto_atTop_mono (le_nextVertCount ε q) tendsto_id
  have hc1 := exists_isCoupling_nextVertCount_binomialRandom hq_lo hq_hi hε_pos (by linarith)
  have hc2 := exists_isCoupling_sprinkling_nextVertCount hsmooth hq_lo hq_hi hε_pos (by linarith)
  have hstep4 := eventually_stepAlpha_nextVertCount_le hsmooth hq_lo hq_hi hε_pos
  filter_upwards [hconc, hnext_top.eventually hconc, hnext_top.eventually hlen, hstep4, hc1, hc2]
    with n hcn hcn' hlen' hst4 ⟨γ₁, hγ₁, hp₁⟩ ⟨γ₂, hγ₂, hp₂⟩
  have hbn' : b (nextVertCount ε q n) - a (nextVertCount ε q n) ≤
      4 * ε * (stepAlpha ε q n : ℝ) := by
    have hst4_real : (stepAlpha ε q (nextVertCount ε q n) : ℝ) ≤ 4 * (stepAlpha ε q n : ℝ) := by
      exact_mod_cast hst4
    have hm := mul_le_mul_of_nonneg_left hst4_real hε_pos.le
    linarith
  exact sub_ge_of_couplings_and_concentration hε_lt hcn hbn' hcn' hγ₁ hp₁ hγ₂ hp₂

/-! ### 3. Non-concentration of `maxTriangleMatchingSize` -/

private lemma measureReal_ge_le_integral_div_fin {n : ℕ} (q₀ : unitInterval)
    {t : ℝ} (ht : 0 < t) :
    (G(Fin n, q₀)).real {G : SimpleGraph (Fin n) | t ≤ (maxTriangleMatchingSize G : ℝ)} ≤
      ((n : ℝ) ^ 3 * (q₀ : ℝ) ^ 3) / t := by
  let S : Set (SimpleGraph (Fin n)) := {G | t ≤ (maxTriangleMatchingSize G : ℝ)}
  have hpt : S.indicator (fun _ ↦ t) ≤ fun G : SimpleGraph (Fin n) ↦ (cliqueNum 3 G : ℝ) :=
    fun G ↦ by
      classical
      have hs_le : (maxTriangleMatchingSize G : ℝ) ≤ (cliqueNum 3 G : ℝ) := by
        rw [cliqueNum_def]; exact_mod_cast maxTriangleMatchingSize_le_card_cliqueFinset G
      by_cases hG : G ∈ S
      · rw [Set.indicator_of_mem hG]; exact le_trans hG hs_le
      · rw [Set.indicator_of_notMem hG]; exact Nat.cast_nonneg _
  have hint := integral_mono (μ := G(Fin n, q₀)) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul,
    integral_card_cliqueFinset_binomialRandom n 3 q₀, show (3 : ℕ).choose 2 = 3 by decide] at hint
  have hch : (n.choose 3 : ℝ) ≤ (n : ℝ) ^ 3 := by
    exact_mod_cast (Nat.choose_le_descFactorial n 3).trans (Nat.descFactorial_le_pow n 3)
  have hm3_le : (n.choose 3 : ℝ) * (q₀ : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 * (q₀ : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_right hch (pow_nonneg q₀.2.1 3)
  exact (le_div_iff₀ ht).mpr (by linarith)

/-- **Absolute-constant non-concentration of `maxTriangleMatchingSize`**: there exists an absolute
constant `ε > 0` (independent of `q`) such that for every smooth probability sequence
`q : ℕ → unitInterval` satisfying `n⁻¹ log n = o(q n)` and `q n = o(n ^ (-2 / 3))`, for infinitely
many `n : ℕ`, every closed interval `[a, b]` of width
`b - a ≤ ε ^ 2 * n ^ (3 / 2) * q(n) ^ (3 / 2)` captures `(maxTriangleMatchingSize G : ℝ)` with
probability strictly less than `1 - ε`. -/
theorem exists_abs_const_frequently_not_concentrated_maxTriangleMatchingSize :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {q : ℕ → unitInterval}, IsSmoothProb q →
      (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)) →
      (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))) →
      ∃ᶠ n : ℕ in atTop,
        ∀ a b : ℝ, b - a ≤ ε ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) →
          (G(Fin n, q n)).real
            {G : SimpleGraph (Fin n) | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a b} < 1 - ε := by
  classical
  let ε : ℝ := 1 / 100
  have hε_pos : 0 < ε := by norm_num
  refine ⟨ε, hε_pos, fun {q} hsmooth hq_lo hq_hi ↦ ?_⟩
  by_contra hnot_freq
  rw [Filter.not_frequently] at hnot_freq
  have hex_ev : ∀ᶠ n : ℕ in atTop,
      ∃ a b : ℝ, 0 ≤ a ∧ b - a ≤ ε * (stepAlpha ε q n : ℝ) ∧
        1 - ε ≤ (G(Fin n, q n)).real
          {G : SimpleGraph (Fin n) | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a b} := by
    filter_upwards [hnot_freq, eventually_two_mul_le_stepAlpha hε_pos hq_lo] with n hn hstep2
    push Not at hn
    obtain ⟨a₀, b₀, hwidth₀, hprob₀⟩ := hn
    refine ⟨max 0 a₀, b₀, le_max_left 0 a₀, ?_, ?_⟩
    · have h1 : b₀ - max 0 a₀ ≤ b₀ - a₀ := sub_le_sub_left (le_max_right 0 a₀) b₀
      have h2 : ε ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) ≤
          ε * (stepAlpha ε q n : ℝ) := by
        have hnn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) :=
          mul_nonneg (rpow_nonneg (Nat.cast_nonneg n) _) (rpow_nonneg (q n).2.1 _)
        have hm := mul_le_mul_of_nonneg_left hstep2.2 hε_pos.le
        nlinarith
      exact h1.trans (hwidth₀.trans h2)
    · refine hprob₀.trans (measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _))
      exact ⟨max_le (Nat.cast_nonneg _) hG.1, hG.2⟩
  let aSeq (n : ℕ) : ℝ :=
    if h : ∃ a b : ℝ, 0 ≤ a ∧ b - a ≤ ε * (stepAlpha ε q n : ℝ) ∧
        1 - ε ≤ (G(Fin n, q n)).real {G | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a b}
    then Classical.choose h else 0
  let bSeq (n : ℕ) : ℝ :=
    if h : ∃ a b : ℝ, 0 ≤ a ∧ b - a ≤ ε * (stepAlpha ε q n : ℝ) ∧
        1 - ε ≤ (G(Fin n, q n)).real {G | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a b}
    then Classical.choose (Classical.choose_spec h) else 0
  have ha_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ aSeq n := by
    filter_upwards [hex_ev] with n hn
    simp only [aSeq, hn, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec hn)).1
  have hlen_ev : ∀ᶠ n : ℕ in atTop, bSeq n - aSeq n ≤ ε * (stepAlpha ε q n : ℝ) := by
    filter_upwards [hex_ev] with n hn
    simp only [aSeq, bSeq, hn, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec hn)).2.1
  have hconc_ev : ∀ᶠ n : ℕ in atTop, 1 - ε ≤ (G(Fin n, q n)).real
      {G | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc (aSeq n) (bSeq n)} := by
    filter_upwards [hex_ev] with n hn
    simp only [aSeq, bSeq, hn, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec hn)).2.2
  have hdrift := eventually_sub_ge_of_interval_concentration hsmooth hq_lo hq_hi hε_pos
    (by norm_num : ε < 1 / 6) hlen_ev hconc_ev
  have hstep_small := (stepAlpha_isLittleO_natCast ε hq_hi).bound (by positivity : 0 < ε / 2)
  have hstep_ge3 := eventually_two_mul_le_stepAlpha hε_pos hq_lo
  have htri_small : ∀ᶠ m : ℕ in atTop, (m : ℝ) ^ 3 * (q m : ℝ) ^ 3 ≤ (ε / 8) * (m : ℝ) := by
    filter_upwards [hq_hi.bound (by positivity : 0 < (ε / 8) ^ ((1 : ℝ) / 3)),
      eventually_ge_atTop 1] with m hm hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    simp only [Real.norm_eq_abs, abs_of_nonneg (q m).2.1,
      abs_of_pos (rpow_pos_of_pos hm_pos _)] at hm
    have hp := pow_le_pow_left₀ (q m).2.1 hm 3
    rw [mul_pow, ← rpow_natCast ((ε / 8) ^ _), ← rpow_mul (by positivity),
      show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, rpow_one,
      ← rpow_natCast ((m : ℝ) ^ _), ← rpow_mul hm_pos.le,
      show (-(2 / 3 : ℝ)) * ((3 : ℕ) : ℝ) = -2 by norm_num] at hp
    calc
      (m : ℝ) ^ 3 * (q m : ℝ) ^ 3
        ≤ (m : ℝ) ^ 3 * ((ε / 8) * (m : ℝ) ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hp (by positivity)
      _ = (ε / 8) * ((m : ℝ) ^ ((3 : ℕ) : ℝ) * (m : ℝ) ^ (-2 : ℝ)) := by
          rw [← rpow_natCast (m : ℝ) 3]; ring
      _ = (ε / 8) * (m : ℝ) := by
          rw [← rpow_add hm_pos, show ((3 : ℕ) : ℝ) + -2 = 1 by norm_num, rpow_one]
  obtain ⟨N₀, hN₀_all⟩ := eventually_atTop.mp
    (eventually_ge_atTop 1 |>.and (ha_nn.and (hconc_ev.and (hdrift.and
      (hstep_ge3.and (hstep_small.and htri_small))))))
  have hN₀_ge1 : 1 ≤ N₀ := (hN₀_all N₀ le_rfl).1
  let seq (k : ℕ) : ℕ := (nextVertCount ε q)^[k] N₀
  have hseq_succ : ∀ k : ℕ, seq (k + 1) = nextVertCount ε q (seq k) :=
    fun k ↦ Function.iterate_succ_apply' (nextVertCount ε q) k N₀
  have hseq_growth : ∀ k : ℕ, N₀ + 3 * k ≤ seq k := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ j ih =>
      have hge : N₀ ≤ seq j := by omega
      have h3 : 3 ≤ stepAlpha ε q (seq j) := (hN₀_all (seq j) hge).2.2.2.2.1.1
      rw [hseq_succ, nextVertCount_def]; omega
  have hex_gt : ∃ k : ℕ, 2 * N₀ < seq k := ⟨N₀, by have := hseq_growth N₀; omega⟩
  let M : ℕ := Nat.find hex_gt
  have hM_pos : 0 < M := by
    by_contra h0
    have hM0 : M = 0 := by omega
    have hspec := Nat.find_spec hex_gt
    change 2 * N₀ < seq M at hspec
    rw [hM0] at hspec; simp only [seq, Function.iterate_zero_apply] at hspec; omega
  let K : ℕ := M - 1
  have hMK : M = K + 1 := by omega
  have hseqK_le : seq K ≤ 2 * N₀ := le_of_not_gt (Nat.find_min hex_gt (by omega))
  have hseqK1_gt : 2 * N₀ < seq (K + 1) := by rw [← hMK]; exact Nat.find_spec hex_gt
  have hseqK_ge : N₀ ≤ seq K := by have := hseq_growth K; omega
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_ge1
  have hseqK_lo : (2 - ε) * (N₀ : ℝ) ≤ (seq K : ℝ) := by
    have hst := (hN₀_all (seq K) hseqK_ge).2.2.2.2.2.1
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] at hst
    have hK_le_real : (seq K : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hseqK_le
    have hgt_real : 2 * (N₀ : ℝ) < (seq K : ℝ) + (stepAlpha ε q (seq K) : ℝ) := by
      have h := hseqK1_gt; rw [hseq_succ, nextVertCount_def] at h; exact_mod_cast h
    dsimp only [ε] at hst ⊢
    linarith
  have htelesc : ∀ k : ℕ,
      (1 / 3 - 5 * ε) * ((seq k : ℝ) - (N₀ : ℝ)) ≤ aSeq (seq k) - aSeq N₀ := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ j ih =>
      have hge : N₀ ≤ seq j := by have := hseq_growth j; omega
      have hdr := (hN₀_all (seq j) hge).2.2.2.1
      rw [← hseq_succ j] at hdr
      linarith
  have haK_ge : (N₀ : ℝ) / 4 ≤ aSeq (seq K) := by
    have ht := htelesc K
    have ha0 : 0 ≤ aSeq N₀ := (hN₀_all N₀ le_rfl).2.1
    dsimp only [ε] at ht hseqK_lo ⊢
    nlinarith
  have hprob_hi : 1 - ε ≤
      (G(Fin (seq K), q (seq K))).real
        {G | (N₀ : ℝ) / 4 ≤ (maxTriangleMatchingSize G : ℝ)} := by
    have hcK := (hN₀_all (seq K) hseqK_ge).2.2.1
    refine hcK.trans (measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _))
    exact haK_ge.trans hG.1
  have hprob_lo : (G(Fin (seq K), q (seq K))).real
      {G | (N₀ : ℝ) / 4 ≤ (maxTriangleMatchingSize G : ℝ)} ≤ ε := by
    have htri := (hN₀_all (seq K) hseqK_ge).2.2.2.2.2.2
    have hK_le_real : (seq K : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast hseqK_le
    calc
      (G(Fin (seq K), q (seq K))).real {G | (N₀ : ℝ) / 4 ≤ (maxTriangleMatchingSize G : ℝ)}
        ≤ ((seq K : ℝ) ^ 3 * (q (seq K) : ℝ) ^ 3) / ((N₀ : ℝ) / 4) :=
          measureReal_ge_le_integral_div_fin (q (seq K)) (by positivity)
      _ ≤ ((ε / 4) * (N₀ : ℝ)) / ((N₀ : ℝ) / 4) :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = ε := by field_simp [hN₀_pos.ne']
  dsimp only [ε] at hprob_hi hprob_lo
  linarith

/-- **Non-concentration of `maxTriangleMatchingSize`**: for any smooth probability
sequence `q : ℕ → unitInterval` satisfying `n⁻¹ log n = o(q n)` and `q n = o(n ^ (-2 / 3))`,
there exists `ε > 0` such that for infinitely many `n : ℕ`, every closed interval `[a, b]` of
width `b - a ≤ ε ^ 2 * n ^ (3 / 2) * q(n) ^ (3 / 2)` captures `(maxTriangleMatchingSize G : ℝ)`
with probability strictly less than `1 - ε`. -/
theorem frequently_not_concentrated_maxTriangleMatchingSize
    {q : ℕ → unitInterval} (hsmooth : IsSmoothProb q)
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop,
      ∀ a b : ℝ, b - a ≤ ε ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) →
        (G(Fin n, q n)).real
          {G : SimpleGraph (Fin n) | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a b} < 1 - ε := by
  obtain ⟨ε, hε, h⟩ := exists_abs_const_frequently_not_concentrated_maxTriangleMatchingSize
  exact ⟨ε, hε, h hsmooth hq_lo hq_hi⟩

/-- **Bounded-diameter non-concentration corollary**: for any smooth probability
sequence `q` with `n⁻¹ log n = o(q n)` and `q n = o(n ^ (-2 / 3))`, there exists `ε > 0` such that
for infinitely many `n`, every bounded set `S : Set ℝ` of diameter
`Metric.diam S ≤ ε ^ 2 * n ^ (3 / 2) * q(n) ^ (3 / 2)` captures `(maxTriangleMatchingSize G : ℝ)`
with probability strictly less than `1 - ε`. -/
theorem frequently_not_concentrated_maxTriangleMatchingSize_of_diam_le
    {q : ℕ → unitInterval} (hsmooth : IsSmoothProb q)
    (hq_lo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hq_hi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop,
      ∀ S : Set ℝ, Bornology.IsBounded S →
        Metric.diam S ≤ ε ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) →
          (G(Fin n, q n)).real
            {G : SimpleGraph (Fin n) | (maxTriangleMatchingSize G : ℝ) ∈ S} < 1 - ε := by
  obtain ⟨ε, hε, hfreq⟩ := frequently_not_concentrated_maxTriangleMatchingSize hsmooth hq_lo hq_hi
  refine ⟨ε, hε, hfreq.mono fun n hn S hbdd hdiam ↦ ?_⟩
  by_cases hne : S.Nonempty
  · let a := sInf S
    let b := a + Metric.diam S
    have hsub : {G : SimpleGraph (Fin n) | (maxTriangleMatchingSize G : ℝ) ∈ S} ⊆
        {G | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a b} := fun G hG ↦ by
      refine ⟨csInf_le hbdd.bddBelow hG, ?_⟩
      have hle_inf : (maxTriangleMatchingSize G : ℝ) - Metric.diam S ≤ a :=
        le_csInf hne fun y hy ↦ by
          have hd := Metric.dist_le_diam_of_mem hbdd hG hy
          rw [Real.dist_eq] at hd
          linarith [le_abs_self ((maxTriangleMatchingSize G : ℝ) - y)]
      dsimp only [b]; linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt (hn a b (by dsimp [b]; linarith))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : {G : SimpleGraph (Fin n) | (maxTriangleMatchingSize G : ℝ) ∈ S} ⊆
        {G | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc 0 0} := by simp [hne]
    have h0 : (0 : ℝ) - 0 ≤ ε ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * (q n : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [sub_self]
      exact mul_nonneg (mul_nonneg (sq_nonneg ε) (rpow_nonneg (Nat.cast_nonneg n) _))
        (rpow_nonneg (q n).2.1 _)
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans_lt (hn 0 0 h0)

/-- Joint intended-domain non-vacuity instantiation of
`frequently_not_concentrated_maxTriangleMatchingSize` on `witnessProb` (`q(n) = n ^ (-4 / 5)`). -/
theorem frequently_not_concentrated_witnessProb :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n : ℕ in atTop,
      ∀ a b : ℝ,
        b - a ≤ ε ^ 2 * (n : ℝ) ^ ((3 : ℝ) / 2) * (witnessProb n : ℝ) ^ ((3 : ℝ) / 2) →
          (G(Fin n, witnessProb n)).real
            {G : SimpleGraph (Fin n) | (maxTriangleMatchingSize G : ℝ) ∈ Set.Icc a b} < 1 - ε :=
  frequently_not_concentrated_maxTriangleMatchingSize isSmoothProb_witnessProb
    inv_mul_log_isLittleO_witnessProb witnessProb_isLittleO_rpow_neg_two_thirds

end Papers.arxiv_2405_13914
