module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.InterpolationStability

import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Positivity of `ϱ_2(z_0, Z)` and Non-Uniqueness (Lemma 8)

Formalization of Lemma 8 (`L1449`–`L1462`) from Section 4 of
`Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Dividing a nonzero `F ∈ CylinderFockSpace α ν` vanishing on `Z` by a power of
  `exp (2π i z) - exp (2π i z₀)` yields `0 < cylinderInterpDist α ν Z z₀` whenever
  `z₀ ∉ cylinderLift Z` (`cylinderInterpDist_pos_of_exists_ne_zero_eq_zero_on`).
- Non-uniqueness and strict positivity `0 < ϱ_2(z₀, Z)` hold unconditionally for finite sets
  (`exists_ne_zero_eq_zero_on_of_finite`, `cylinderInterpDist_pos_of_finite`), whenever
  `insert w Z` is interpolating (`exists_ne_zero_eq_zero_on_of_insert_interpolating`,
  `cylinderInterpDist_pos_of_insert_interpolating`), and for subcritical interpolating sets
  with `D⁺(Z) < α / π` (`cylinderInterpDist_pos_of_upperBeurlingDensity_lt`).
  (The unrestricted claim for arbitrary interpolating sets fails at the critical lattice
  `Z = {i k : k ∈ ℤ}`, `α = π`, `ν = 0`; see `InterpolationNecessity.lean`.)

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Lemma 8 (`L1449`–`L1462`, `\label{lem-sup}`):
  `cylinderInterpDist_pos_of_exists_ne_zero_eq_zero_on`, `cylinderInterpDist_pos_of_finite`,
  `cylinderInterpDist_pos_of_insert_interpolating`,
  `cylinderInterpDist_pos_of_upperBeurlingDensity_lt`.

## Formalization notes

See `README.md#formalization-notes` and `InterpolationNecessity.lean`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise lp

namespace Papers.arxiv_2412_21094

private lemma isCompact_rect_box (a b c d : ℝ) :
    IsCompact {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} := by
  have heq : {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d} =
      Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c d) := by
    ext z; simp only [mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
    refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨z.re, z.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.ext rfl rfl⟩, ?_⟩
    rintro ⟨x, y, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    simp [Complex.equivRealProdCLM_symm_apply, h1, h2, h3, h4]
  rw [heq]; exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

private lemma isClosed_range_add_int (w₀ : ℂ) :
    IsClosed (range (fun k : ℤ ↦ w₀ + (k : ℂ))) := by
  refine isSeqClosed_iff_isClosed.mp ?_
  rintro u x hu hux
  obtain ⟨k_seq, hk_eq⟩ := Classical.axiomOfChoice (fun n ↦ hu n)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hux.cauchySeq (1 / 2) (by norm_num)
  refine ⟨k_seq N, (tendsto_nhds_unique hux
    ((tendsto_const_nhds (x := w₀ + (k_seq N : ℂ))).congr' ?_)).symm⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hd := hN n hn N le_rfl
  rw [← hk_eq n, ← hk_eq N, dist_eq_norm] at hd
  have hdiff0 : k_seq n - k_seq N = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ ‖(w₀ + (k_seq n : ℂ)) - (w₀ + (k_seq N : ℂ))‖ := by
      rw [show (w₀ + (k_seq n : ℂ)) - (w₀ + (k_seq N : ℂ)) = ((k_seq n - k_seq N : ℤ) : ℂ) by
        push_cast; ring, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs hne
    linarith
  rw [← hk_eq n, sub_eq_zero.mp hdiff0]

/-! ### 1. Lemma 8 (`L1449`–`L1462`, `\label{lem-sup}`): Division and Positivity of `ϱ_2` -/

private def cylExpSub (w₀ z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z) - Complex.exp (2 * Real.pi * Complex.I * w₀)

private lemma differentiable_cylExpSub (w₀ : ℂ) : Differentiable ℂ (cylExpSub w₀) := by
  unfold cylExpSub; fun_prop

private lemma cylExpSub_add_int (w₀ z : ℂ) (k : ℤ) :
    cylExpSub w₀ (z + (k : ℂ)) = cylExpSub w₀ z := by
  dsimp only [cylExpSub]
  rw [show 2 * Real.pi * Complex.I * (z + (k : ℂ)) =
      (2 * Real.pi * Complex.I * z) + (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma cylExpSub_eq_zero_iff (w₀ z : ℂ) :
    cylExpSub w₀ z = 0 ↔ ∃ k : ℤ, z = w₀ + (k : ℂ) := by
  dsimp only [cylExpSub]; rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
  have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  constructor
  · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
    apply mul_left_cancel₀ h2pi
    calc (2 * Real.pi * Complex.I) * z
        = 2 * Real.pi * Complex.I * w₀ + (k : ℂ) * (2 * Real.pi * Complex.I) := hk
      _ = (2 * Real.pi * Complex.I) * (w₀ + (k : ℂ)) := by ring
  · rintro ⟨k, rfl⟩; exact ⟨k, by ring⟩

private lemma analyticOrderAt_cylExpSub_eq_one (w₀ z : ℂ) (hz : cylExpSub w₀ z = 0) :
    analyticOrderAt (cylExpSub w₀) z = 1 := by
  have hd : HasDerivAt (cylExpSub w₀)
      (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * z)) z := by
    have h0 := ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I)).cexp.sub_const
      (Complex.exp (2 * Real.pi * Complex.I * w₀))
    simp only [mul_one] at h0
    change HasDerivAt (fun x ↦ Complex.exp (2 * Real.pi * Complex.I * x) -
      Complex.exp (2 * Real.pi * Complex.I * w₀)) _ z
    exact h0.congr_deriv (mul_comm _ _)
  refine ((differentiable_cylExpSub w₀).analyticAt z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    hz ?_
  rw [hd.deriv]; simp [Real.pi_ne_zero, Complex.I_ne_zero, Complex.exp_ne_zero]

private lemma norm_cylExpSub_ge_of_abs_im_sub_ge_one (w₀ z : ℂ) (hy : 1 ≤ |z.im - w₀.im|) :
    (1 - Real.exp (-2 * Real.pi)) * Real.exp (-2 * Real.pi * w₀.im) ≤ ‖cylExpSub w₀ z‖ := by
  have hnorm_exp : ∀ u : ℂ,
      ‖Complex.exp (2 * Real.pi * Complex.I * u)‖ = Real.exp (-2 * Real.pi * u.im) := fun u ↦ by
    rw [Complex.norm_exp]; congr 1
    simp [Complex.mul_re, Complex.mul_im]
  dsimp only [cylExpSub]
  rcases le_or_gt 0 (z.im - w₀.im) with hge | hlt
  · rw [abs_of_nonneg hge] at hy
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * w₀)‖ -
        ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ ≤
          ‖Complex.exp (2 * Real.pi * Complex.I * z) -
            Complex.exp (2 * Real.pi * Complex.I * w₀)‖ :=
      (norm_sub_norm_le _ _).trans_eq (norm_sub_rev _ _)
    rw [hnorm_exp w₀, hnorm_exp z] at h1
    have h2 : Real.exp (-2 * Real.pi * z.im) ≤
        Real.exp (-2 * Real.pi) * Real.exp (-2 * Real.pi * w₀.im) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith
  · rw [abs_of_neg hlt] at hy
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * z)‖ -
        ‖Complex.exp (2 * Real.pi * Complex.I * w₀)‖ ≤
          ‖Complex.exp (2 * Real.pi * Complex.I * z) -
            Complex.exp (2 * Real.pi * Complex.I * w₀)‖ := norm_sub_norm_le _ _
    rw [hnorm_exp w₀, hnorm_exp z] at h1
    have h2 : Real.exp (2 * Real.pi) * Real.exp (-2 * Real.pi * w₀.im) ≤
        Real.exp (-2 * Real.pi * z.im) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have hexp_ge : 1 - Real.exp (-2 * Real.pi) ≤ Real.exp (2 * Real.pi) - 1 := by
      have ha : 0 ≤ Real.exp (-2 * Real.pi) := (Real.exp_pos _).le
      have hb : 2 * Real.pi + 1 ≤ Real.exp (2 * Real.pi) := Real.add_one_le_exp (2 * Real.pi)
      have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      linarith
    have hpos_w := Real.exp_pos (-2 * Real.pi * w₀.im)
    nlinarith

private lemma exists_cylinderFock_div_cylExpSub {α ν : ℝ} [hα : Fact (0 < α)]
    (H : CylinderFockSpace α ν) (hH_ne : (H : ℂ → ℂ) ≠ 0) (w₀ : ℂ) (m : ℕ)
    (hm : m ≤ analyticOrderNatAt (H : ℂ → ℂ) w₀) :
    ∃ G : CylinderFockSpace α ν,
      (∀ z : ℂ, (∀ k : ℤ, z ≠ w₀ + (k : ℂ)) → G z = H z / (cylExpSub w₀ z) ^ m) ∧
      analyticOrderNatAt (G : ℂ → ℂ) w₀ = analyticOrderNatAt (H : ℂ → ℂ) w₀ - m := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact ⟨H, fun z _ ↦ by simp, by simp⟩
  set n : ℕ := analyticOrderNatAt (H : ℂ → ℂ) w₀
  have hH_top : ∀ c : ℂ, analyticOrderAt (H : ℂ → ℂ) c ≠ ⊤ := by
    intro c htop
    have hev : (H : ℂ → ℂ) =ᶠ[𝓝 c] 0 := analyticOrderAt_eq_top.mp htop
    have han : AnalyticOnNhd ℂ (H : ℂ → ℂ) univ :=
      H.differentiable.differentiableOn.analyticOnNhd isOpen_univ
    have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ c) (Filter.Eventually.frequently (nhdsWithin_le_nhds hev))
    exact hH_ne (funext fun z ↦ hzero (mem_univ z))
  have hord_w₀ : analyticOrderAt (H : ℂ → ℂ) w₀ = (n : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt (hH_top w₀)).symm
  obtain ⟨g₀, hg₀_an, hg₀_ne, hg₀_eq⟩ :=
    ((H.differentiable.analyticAt w₀).analyticOrderAt_eq_natCast).mp hord_w₀
  have hord_shift : ∀ k : ℤ, analyticOrderAt (H : ℂ → ℂ) (w₀ + (k : ℂ)) = (n : ℕ∞) := by
    intro k
    let c_k : ℂ → ℂ := fun z ↦
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) +
        (α / 2 : ℂ) * (k : ℂ) ^ 2 + (α : ℂ) * z * (k : ℂ))
    have hc_diff : Differentiable ℂ c_k := by unfold c_k; fun_prop
    let g_k : ℂ → ℂ := fun u ↦ c_k (u - (k : ℂ)) * g₀ (u - (k : ℂ))
    have hg_k_an : AnalyticAt ℂ g_k (w₀ + (k : ℂ)) :=
      ((hc_diff.analyticAt w₀).comp_sub (k : ℂ)).mul (hg₀_an.comp_sub (k : ℂ))
    have hg_k_ne : g_k (w₀ + (k : ℂ)) ≠ 0 := by
      dsimp only [g_k]; rw [add_sub_cancel_right]
      exact mul_ne_zero (Complex.exp_ne_zero _) hg₀_ne
    refine ((H.differentiable.analyticAt (w₀ + (k : ℂ))).analyticOrderAt_eq_natCast).mpr
      ⟨g_k, hg_k_an, hg_k_ne, ?_⟩
    have hcont : ContinuousAt (fun u : ℂ ↦ u - (k : ℂ)) (w₀ + (k : ℂ)) := by fun_prop
    have hmem : ∀ᶠ u in 𝓝 (w₀ + (k : ℂ)),
        (H : ℂ → ℂ) (u - (k : ℂ)) = ((u - (k : ℂ)) - w₀) ^ n • g₀ (u - (k : ℂ)) := by
      have htend : Tendsto (fun u : ℂ ↦ u - (k : ℂ)) (𝓝 (w₀ + (k : ℂ))) (𝓝 w₀) := by
        simpa [add_sub_cancel_right] using hcont.tendsto
      exact htend.eventually hg₀_eq
    filter_upwards [hmem] with u hu
    have hqp := H.isCylinderQuasiPeriodic (u - (k : ℂ)) k
    rw [sub_add_cancel] at hqp
    change H u = (u - (w₀ + (k : ℂ))) ^ n * g_k u
    rw [hqp, hu, smul_eq_mul]
    dsimp only [g_k, c_k]
    have hsub_eq : u - (k : ℂ) - w₀ = u - (w₀ + (k : ℂ)) := by ring
    rw [hsub_eq]; ring
  have hloc_ex : ∀ k : ℤ, ∃ loc : ℂ → ℂ, AnalyticAt ℂ loc (w₀ + (k : ℂ)) ∧
      (∀ᶠ z in 𝓝[≠] (w₀ + (k : ℂ)), loc z = H z / (cylExpSub w₀ z) ^ m) ∧
      (k = 0 → analyticOrderAt loc w₀ = ((n - m : ℕ) : ℕ∞)) := by
    intro k
    set c : ℂ := w₀ + (k : ℂ)
    obtain ⟨h₁, hh₁_an, hh₁_ne, hh₁_eq⟩ :=
      ((H.differentiable.analyticAt c).analyticOrderAt_eq_natCast).mp (hord_shift k)
    have hpow_ord : analyticOrderAt (fun z ↦ (cylExpSub w₀ z) ^ m) c = (m : ℕ∞) := by
      have hz0 : cylExpSub w₀ c = 0 := (cylExpSub_eq_zero_iff w₀ c).mpr ⟨k, rfl⟩
      change analyticOrderAt ((cylExpSub w₀) ^ m) c = (m : ℕ∞)
      rw [analyticOrderAt_pow ((differentiable_cylExpSub w₀).analyticAt c) m,
        analyticOrderAt_cylExpSub_eq_one w₀ c hz0, nsmul_eq_mul, mul_one]
    obtain ⟨h₂, hh₂_an, hh₂_ne, hh₂_eq⟩ :=
      (AnalyticAt.pow ((differentiable_cylExpSub w₀).analyticAt c) m).analyticOrderAt_eq_natCast.mp
        hpow_ord
    let loc : ℂ → ℂ := fun z ↦ (z - c) ^ (n - m) * (h₁ z / h₂ z)
    have hloc_an : AnalyticAt ℂ loc c :=
      ((analyticAt_id.sub analyticAt_const).pow (n - m)).mul (hh₁_an.div hh₂_an hh₂_ne)
    refine ⟨loc, hloc_an, ?_, fun hk0 ↦ ?_⟩
    · have hnhds : ∀ᶠ z in 𝓝[≠] c,
          (H : ℂ → ℂ) z = (z - c) ^ n • h₁ z ∧
          (cylExpSub w₀ z) ^ m = (z - c) ^ m • h₂ z ∧ z ≠ c := by
        filter_upwards [nhdsWithin_le_nhds hh₁_eq, nhdsWithin_le_nhds hh₂_eq,
          self_mem_nhdsWithin] with z hz1 hz2 hzne
        exact ⟨hz1, hz2, hzne⟩
      filter_upwards [hnhds] with z ⟨hz1, hz2, hzne⟩
      have hzc : z - c ≠ 0 := sub_ne_zero.mpr hzne
      dsimp only [loc]
      rw [hz1, hz2, smul_eq_mul, smul_eq_mul, ← Nat.sub_add_cancel hm, pow_add]
      field_simp [hzc]
      rw [Nat.add_sub_cancel]; ring
    · subst hk0
      have hc0 : c = w₀ := by simp [c]
      have hloc_an₀ : AnalyticAt ℂ loc w₀ := by rwa [hc0] at hloc_an
      have hh₁_an₀ : AnalyticAt ℂ h₁ w₀ := by rwa [hc0] at hh₁_an
      have hh₂_an₀ : AnalyticAt ℂ h₂ w₀ := by rwa [hc0] at hh₂_an
      have hq_an : AnalyticAt ℂ (fun z ↦ h₁ z / h₂ z) w₀ :=
        hh₁_an₀.div hh₂_an₀ (by rwa [hc0] at hh₂_ne)
      have hq_ne : h₁ w₀ / h₂ w₀ ≠ 0 := div_ne_zero (by rwa [hc0] at hh₁_ne)
        (by rwa [hc0] at hh₂_ne)
      refine hloc_an₀.analyticOrderAt_eq_natCast.mpr
        ⟨fun z ↦ h₁ z / h₂ z, hq_an, hq_ne,
          Eventually.of_forall fun z ↦ by simp [loc, hc0, smul_eq_mul]⟩
  choose loc hloc_an hloc_ev hloc_ord0 using hloc_ex
  let G₀ : ℂ → ℂ := fun z ↦
    if h : ∃ k : ℤ, z = w₀ + (k : ℂ) then loc h.choose z else H z / (cylExpSub w₀ z) ^ m
  have hG₀_notMem :
      ∀ z : ℂ, (∀ k : ℤ, z ≠ w₀ + (k : ℂ)) → G₀ z = H z / (cylExpSub w₀ z) ^ m := by
    intro z hz; dsimp only [G₀]; exact dite_eq_right fun hex ↦ absurd hex (not_exists.mpr hz)
  have hball_sub : ∀ (k : ℤ) (z : ℂ), z ∈ Metric.ball (w₀ + (k : ℂ)) (1 / 2) →
      z ≠ w₀ + (k : ℂ) → ∀ j : ℤ, z ≠ w₀ + (j : ℂ) := by
    intro k z hz hne j hzj
    have hjk : j ≠ k := fun h ↦ hne (by rw [hzj, h])
    have hd1 : dist z (w₀ + (k : ℂ)) < 1 / 2 := Metric.mem_ball.mp hz
    have hd2 : (1 : ℝ) ≤ dist (w₀ + (j : ℂ)) (w₀ + (k : ℂ)) := by
      rw [dist_eq_norm, show w₀ + (j : ℂ) - (w₀ + (k : ℂ)) = ((j - k : ℤ) : ℂ) by
        push_cast; ring, Complex.norm_intCast]
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hjk)
    rw [hzj] at hd1; linarith
  have hG₀_near_k : ∀ k : ℤ, G₀ =ᶠ[𝓝 (w₀ + (k : ℂ))] loc k := by
    intro k
    have hpunct := eventually_nhdsWithin_iff.mp (hloc_ev k)
    have hball := Metric.ball_mem_nhds (w₀ + (k : ℂ)) (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hpunct, hball] with z hz_loc hz_ball
    by_cases hzk : z = w₀ + (k : ℂ)
    · subst hzk
      have hex : ∃ j : ℤ, w₀ + (k : ℂ) = w₀ + (j : ℂ) := ⟨k, rfl⟩
      dsimp only [G₀]; rw [dite_eq_left hex]
      have hch : hex.choose = k := Int.cast_inj.mp (add_left_cancel hex.choose_spec.symm)
      rw [hch]
    · rw [hG₀_notMem z (hball_sub k z hz_ball hzk), hz_loc hzk]
  have hG₀_diff : Differentiable ℂ G₀ := by
    intro z
    by_cases hz : ∃ k : ℤ, z = w₀ + (k : ℂ)
    · obtain ⟨k, rfl⟩ := hz
      exact ((hloc_an k).congr (EventuallyEq.symm (hG₀_near_k k))).differentiableAt
    · push Not at hz
      have hne0 : (cylExpSub w₀ z) ^ m ≠ 0 :=
        pow_ne_zero m (mt (cylExpSub_eq_zero_iff w₀ z).mp (not_exists.mpr hz))
      have hopen : IsOpen {u : ℂ | (cylExpSub w₀ u) ^ m ≠ 0} :=
        isOpen_ne.preimage ((differentiable_cylExpSub w₀).pow m).continuous
      have hev : G₀ =ᶠ[𝓝 z] fun u ↦ H u / (cylExpSub w₀ u) ^ m := by
        filter_upwards [hopen.mem_nhds hne0] with u hu
        exact hG₀_notMem u fun k huk ↦ hu (by
          rw [(cylExpSub_eq_zero_iff w₀ u).mpr ⟨k, huk⟩, zero_pow hm_pos.ne'])
      have hdiff_quot : DifferentiableAt ℂ (fun u ↦ H u / (cylExpSub w₀ u) ^ m) z :=
        (H.differentiable z).div (((differentiable_cylExpSub w₀) z).pow m) hne0
      exact hdiff_quot.congr_of_eventuallyEq hev
  have hG₀_qp : IsCylinderQuasiPeriodic α ν G₀ := by
    intro z l
    have hcont1 : ContinuousAt (fun u : ℂ ↦ G₀ (u + (l : ℂ))) z :=
      (hG₀_diff.continuous.comp (continuous_id.add continuous_const)).continuousAt
    have hcont2 : ContinuousAt (fun u : ℂ ↦
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (ν : ℂ) +
          (α / 2 : ℂ) * (l : ℂ) ^ 2 + (α : ℂ) * u * (l : ℂ)) * G₀ u) z := by
      have := hG₀_diff.continuous; fun_prop
    have hev_not : ∀ᶠ u in 𝓝[≠] z, ∀ k : ℤ, u ≠ w₀ + (k : ℂ) := by
      by_cases hz_mem : ∃ k₀ : ℤ, z = w₀ + (k₀ : ℂ)
      · obtain ⟨k₀, rfl⟩ := hz_mem
        have h1 : Metric.ball (w₀ + (k₀ : ℂ)) (1 / 2) ∈ 𝓝[≠] (w₀ + (k₀ : ℂ)) :=
          nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2))
        filter_upwards [h1, self_mem_nhdsWithin] with u hub hune
        exact hball_sub k₀ u hub hune
      · push Not at hz_mem
        have hopen : IsOpen (range (fun k : ℤ ↦ w₀ + (k : ℂ)))ᶜ :=
          isOpen_compl_iff.mpr (isClosed_range_add_int w₀)
        have hz_not : z ∈ (range (fun k : ℤ ↦ w₀ + (k : ℂ)))ᶜ := by
          rintro ⟨k, rfl⟩; exact hz_mem k rfl
        filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hz_not)] with u hu k huk
        exact hu ⟨k, huk.symm⟩
    have hpunct : ∀ᶠ u in 𝓝[≠] z, G₀ (u + (l : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (l : ℂ) * (ν : ℂ) +
          (α / 2 : ℂ) * (l : ℂ) ^ 2 + (α : ℂ) * u * (l : ℂ)) * G₀ u := by
      filter_upwards [hev_not] with u hu
      have hul : ∀ k : ℤ, u + (l : ℂ) ≠ w₀ + (k : ℂ) := fun k huk ↦
        hu (k - l) (by push_cast; linear_combination huk)
      rw [hG₀_notMem (u + (l : ℂ)) hul, hG₀_notMem u hu, H.isCylinderQuasiPeriodic u l,
        cylExpSub_add_int]
      ring
    exact tendsto_nhds_unique (hcont1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm hpunct))
  have hG₀_memLp : MemLp G₀ 2 (cylinderGaussianMeasure α) := by
    rw [memLp_two_iff_integrable_sq_norm hG₀_diff.continuous.aestronglyMeasurable,
      integrable_cylinderGaussianMeasure_iff]
    let S_mid : Set ℂ := cylinderStrip ∩ {z : ℂ | |z.im - w₀.im| ≤ 1}
    let S_far : Set ℂ := cylinderStrip \ {z : ℂ | |z.im - w₀.im| ≤ 1}
    have hunion : cylinderStrip = S_mid ∪ S_far := (inter_union_sdiff _ _).symm
    have hcont_int : Continuous (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2) • ‖G₀ z‖ ^ 2) := by
      have := hG₀_diff.continuous; fun_prop
    have hint_mid :
        IntegrableOn (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2) • ‖G₀ z‖ ^ 2) S_mid volume := by
      refine (hcont_int.continuousOn.integrableOn_compact
        (isCompact_rect_box 0 1 (w₀.im - 1) (w₀.im + 1))).mono_set fun z ⟨hzs, hzim⟩ ↦ ?_
      have hs := mem_cylinderStrip_iff.mp hzs
      have ha := abs_le.mp (show |z.im - w₀.im| ≤ 1 from hzim)
      exact ⟨hs.1, hs.2.le, by linarith [ha.1], by linarith [ha.2]⟩
    have hint_far :
        IntegrableOn (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2) • ‖G₀ z‖ ^ 2) S_far volume := by
      let C₀ : ℝ := (1 - Real.exp (-2 * Real.pi)) * Real.exp (-2 * Real.pi * w₀.im)
      have hC₀_pos : 0 < C₀ := by
        have h1 : 0 < 1 - Real.exp (-2 * Real.pi) :=
          sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
        positivity
      have hH_int : IntegrableOn (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2) • ‖H z‖ ^ 2)
          cylinderStrip volume :=
        (integrable_cylinderGaussianMeasure_iff α).mp H.integrable_norm_sq
      refine (hH_int.mono_set sdiff_subset |>.const_mul ((C₀⁻¹ ^ m) ^ 2)).mono'
        hcont_int.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_cylinderStrip.diff
        (measurableSet_Iic.preimage ((continuous_im.sub continuous_const).abs.measurable)))]
        with z ⟨_, hz_gt⟩
      simp only [mem_ofPred_eq, not_le] at hz_gt
      have hz_not : ∀ k : ℤ, z ≠ w₀ + (k : ℂ) := fun k huk ↦ by
        have him : z.im = w₀.im := by simpa using congrArg Complex.im huk
        rw [him, sub_self, abs_zero] at hz_gt; linarith
      have hlow : C₀ ≤ ‖cylExpSub w₀ z‖ := norm_cylExpSub_ge_of_abs_im_sub_ge_one w₀ z hz_gt.le
      have hGz : ‖G₀ z‖ ≤ C₀⁻¹ ^ m * ‖H z‖ := by
        rw [hG₀_notMem z hz_not, norm_div, norm_pow, div_eq_mul_inv, mul_comm, ← inv_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (inv_anti₀ hC₀_pos hlow) m) (norm_nonneg _)
      rw [Real.norm_of_nonneg (by positivity), smul_eq_mul, smul_eq_mul]
      have hsq : ‖G₀ z‖ ^ 2 ≤ (C₀⁻¹ ^ m) ^ 2 * ‖H z‖ ^ 2 := by
        have := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ C₀⁻¹ ^ m * ‖H z‖)).mpr hGz
        rwa [mul_pow] at this
      calc Real.exp (-α * ‖z‖ ^ 2) * ‖G₀ z‖ ^ 2
          ≤ Real.exp (-α * ‖z‖ ^ 2) * ((C₀⁻¹ ^ m) ^ 2 * ‖H z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = (C₀⁻¹ ^ m) ^ 2 * (Real.exp (-α * ‖z‖ ^ 2) * ‖H z‖ ^ 2) := by ring
    rw [hunion]; exact hint_mid.union hint_far
  let G : CylinderFockSpace α ν := CylinderFockSpace.ofEntire hG₀_diff hG₀_qp hG₀_memLp
  have hG_coe : (G : ℂ → ℂ) = G₀ := funext fun z ↦ CylinderFockSpace.ofEntire_apply _ _ _ z
  refine ⟨G, fun z hz ↦ by rw [hG_coe, hG₀_notMem z hz], ?_⟩
  have hord_G : analyticOrderAt (G : ℂ → ℂ) w₀ = ((n - m : ℕ) : ℕ∞) := by
    rw [hG_coe]
    have h0 : G₀ =ᶠ[𝓝 w₀] loc 0 := by simpa using hG₀_near_k 0
    rw [analyticOrderAt_congr h0, hloc_ord0 0 rfl]
  simp [analyticOrderNatAt, hord_G, ENat.toNat_sub]

/-- **Lemma 8 division step (`L1458`–`L1462`, `\label{lem-sup}`)**: if there exists a nonzero
`F ∈ CylinderFockSpace α ν` vanishing identically on `Z`, then `0 < cylinderInterpDist α ν Z z₀`
for every `z₀ ∉ cylinderLift Z`. -/
theorem cylinderInterpDist_pos_of_exists_ne_zero_eq_zero_on {α ν : ℝ} [hα : Fact (0 < α)]
    {Z : Set ℂ} {F : CylinderFockSpace α ν} (hF_ne : (F : ℂ → ℂ) ≠ 0)
    (hF_Z : ∀ ζ ∈ Z, F ζ = 0) {z₀ : ℂ} (hz₀ : z₀ ∉ cylinderLift Z) :
    0 < cylinderInterpDist α ν Z z₀ := by
  set m : ℕ := analyticOrderNatAt (F : ℂ → ℂ) z₀
  obtain ⟨G, hG_eq, hG_ord⟩ := exists_cylinderFock_div_cylExpSub F hF_ne z₀ m le_rfl
  have hm_sub : m - m = 0 := Nat.sub_self m
  rw [hm_sub] at hG_ord
  have hG_top : analyticOrderAt (G : ℂ → ℂ) z₀ ≠ ⊤ := by
    intro htop
    have hev : (G : ℂ → ℂ) =ᶠ[𝓝 z₀] 0 := analyticOrderAt_eq_top.mp htop
    have han : AnalyticOnNhd ℂ (G : ℂ → ℂ) univ :=
      G.differentiable.differentiableOn.analyticOnNhd isOpen_univ
    have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (mem_univ z₀) (Filter.Eventually.frequently (nhdsWithin_le_nhds hev))
    have hGz : ∀ z : ℂ, (∀ k : ℤ, z ≠ z₀ + (k : ℂ)) → (F : ℂ → ℂ) z = 0 := by
      intro z hz
      have h1 := hG_eq z hz
      have hz0 : (G : ℂ → ℂ) z = 0 := hzero (mem_univ z)
      rw [hz0, eq_comm, div_eq_zero_iff] at h1
      have hpow_ne : (cylExpSub z₀ z) ^ m ≠ 0 :=
        pow_ne_zero m (mt (cylExpSub_eq_zero_iff z₀ z).mp (not_exists.mpr hz))
      exact h1.resolve_right hpow_ne
    have hF_nhds : (F : ℂ → ℂ) =ᶠ[𝓝 (z₀ + (1 / 2 : ℝ))] 0 := by
      have hopen : IsOpen (range (fun k : ℤ ↦ z₀ + (k : ℂ)))ᶜ :=
        isOpen_compl_iff.mpr (isClosed_range_add_int z₀)
      have hnot : z₀ + (1 / 2 : ℝ) ∈ (range (fun k : ℤ ↦ z₀ + (k : ℂ)))ᶜ := by
        rintro ⟨k, hk⟩
        have hre := congrArg Complex.re hk; simp at hre
        rcases le_or_gt k 0 with hk0 | hk1
        · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
          linarith
        · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
      filter_upwards [hopen.mem_nhds hnot] with z hz_in
      exact hGz z fun k huk ↦ hz_in ⟨k, huk.symm⟩
    have hanF : AnalyticOnNhd ℂ (F : ℂ → ℂ) univ :=
      F.differentiable.differentiableOn.analyticOnNhd isOpen_univ
    exact hF_ne (funext fun z ↦ hanF.eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ _)
      (Filter.Eventually.frequently (nhdsWithin_le_nhds hF_nhds)) (mem_univ z))
  have hGz₀_ne : G z₀ ≠ 0 := by
    intro hGz₀
    have hne0 : analyticOrderAt (G : ℂ → ℂ) z₀ ≠ 0 :=
      ((G.differentiable.analyticAt z₀).analyticOrderAt_ne_zero).mpr hGz₀
    rw [← Nat.cast_analyticOrderNatAt hG_top, hG_ord, Nat.cast_zero] at hne0
    exact hne0 rfl
  have hG_norm_pos : 0 < ‖G‖ := by
    by_contra h0
    have hG0 : G = 0 := norm_le_zero_iff.mp (not_lt.mp h0)
    rw [hG0, RKHS.coe_zero, Pi.zero_apply] at hGz₀_ne
    exact hGz₀_ne rfl
  let G₀ : CylinderFockSpace α ν := ((‖G‖ : ℝ)⁻¹ : ℂ) • G
  have hG₀_Z : ∀ ζ ∈ Z, G₀ ζ = 0 := by
    intro ζ hζ
    have hζ_not : ∀ k : ℤ, ζ ≠ z₀ + (k : ℂ) := fun k huk ↦
      hz₀ (mem_cylinderLift_iff.mpr ⟨ζ, hζ, -k, by push_cast; rw [huk]; ring⟩)
    dsimp only [G₀]; rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hG_eq ζ hζ_not,
      hF_Z ζ hζ, zero_div, mul_zero]
  have hG₀_norm : ‖G₀‖ ≤ 1 := by
    rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg (norm_nonneg G),
      inv_mul_cancel₀ hG_norm_pos.ne']
  have hG₀_z₀ : G₀ z₀ ≠ 0 := by
    dsimp only [G₀]; rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hG_norm_pos.ne')) hGz₀_ne
  rw [cylinderInterpDist_def]
  refine lt_of_lt_of_le (by positivity : 0 < ‖G₀ z₀‖ * Real.exp (-(α / 2) * ‖z₀‖ ^ 2)) ?_
  refine le_csSup ⟨cylinderFockPointwiseConst α, ?_⟩ ⟨G₀, hG₀_Z, hG₀_norm, rfl⟩
  rintro _ ⟨H, _, hH1, rfl⟩
  calc ‖H z₀‖ * Real.exp (-(α / 2) * ‖z₀‖ ^ 2)
      ≤ (cylinderFockPointwiseConst α * Real.exp (α / 2 * ‖z₀‖ ^ 2) * ‖H‖) *
          Real.exp (-(α / 2) * ‖z₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (H.norm_apply_le z₀) (Real.exp_pos _).le
    _ = cylinderFockPointwiseConst α * ‖H‖ := by
        rw [mul_right_comm _ ‖H‖, mul_assoc (cylinderFockPointwiseConst α), ← Real.exp_add,
          show α / 2 * ‖z₀‖ ^ 2 + -(α / 2) * ‖z₀‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one]
    _ ≤ cylinderFockPointwiseConst α :=
        mul_le_of_le_one_right (cylinderFockPointwiseConst_pos α).le hH1

private lemma cylinderFockMode_neg_succ (α ν : ℝ) [Fact (0 < α)] (i : ℕ) (z : ℂ) :
    cylinderFockMode α ν (-((i + 1 : ℕ) : ℤ)) z =
      Complex.exp (-2 * Real.pi * Complex.I * z) * cylinderFockMode α ν (-(i : ℤ)) z := by
  rw [cylinderFockMode_apply, cylinderFockMode_apply, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Every finite set `S : Set ℂ` fails to be a uniqueness set for `CylinderFockSpace α ν`: there
exists a nonzero trigonometric-mode combination vanishing identically on `S`. -/
theorem exists_ne_zero_eq_zero_on_of_finite {α ν : ℝ} [Fact (0 < α)] {S : Set ℂ}
    (hS : S.Finite) :
    ∃ F : CylinderFockSpace α ν, (F : ℂ → ℂ) ≠ 0 ∧ ∀ ζ ∈ S, F ζ = 0 := by
  classical
  have hfin : ∀ T : Finset ℂ, ∃ c : ℕ → ℂ, c T.card = 1 ∧ (∀ j, T.card < j → c j = 0) ∧
      ∀ z : ℂ, (∑ i ∈ Finset.range (T.card + 1), c i • cylinderFockMode α ν (-(i : ℤ))) z =
        (∏ a ∈ T, (Complex.exp (-2 * Real.pi * Complex.I * z) -
          Complex.exp (-2 * Real.pi * Complex.I * a))) * cylinderFockMode α ν 0 z := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨fun i ↦ if i = 0 then 1 else 0, by simp, fun j hj ↦ ?_, fun z ↦ by simp⟩
      rw [Finset.card_empty] at hj
      exact ite_eq_right fun h ↦ absurd h hj.ne'
    | insert a U ha ih =>
      obtain ⟨c, hc_top, hc_zero, hF_eq⟩ := ih
      let μ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * a)
      let c' : ℕ → ℂ := fun i ↦ (if i = 0 then 0 else c (i - 1)) - μ * c i
      have hcard : (insert a U).card = U.card + 1 := Finset.card_insert_of_notMem ha
      refine ⟨c', ?_, ?_, fun z ↦ ?_⟩
      · dsimp only [c']
        rw [hcard, ite_eq_right fun h ↦ absurd h (Nat.succ_ne_zero U.card),
          Nat.succ_sub_one, hc_top, hc_zero _ (Nat.lt_succ_self U.card), mul_zero, sub_zero]
      · intro j hj; rw [hcard] at hj; dsimp only [c']
        have hj0 : j ≠ 0 := by omega
        rw [ite_eq_right fun h ↦ absurd h hj0,
          hc_zero (j - 1) (by omega), hc_zero j (by omega), mul_zero, sub_zero]
      · have hsplit :
            (∑ i ∈ Finset.range ((insert a U).card + 1), c' i • cylinderFockMode α ν (-(i : ℤ))) =
              (∑ i ∈ Finset.range (U.card + 1),
                c i • cylinderFockMode α ν (-((i + 1 : ℕ) : ℤ))) -
                μ • ∑ i ∈ Finset.range (U.card + 1), c i • cylinderFockMode α ν (-(i : ℤ)) := by
          rw [hcard, Finset.sum_range_succ' (fun i ↦ c' i • cylinderFockMode α ν (-(i : ℤ)))]
          have h0 : c' 0 • cylinderFockMode α ν (-(↑(0 : ℕ) : ℤ)) =
              -(μ • (c 0 • cylinderFockMode α ν (-(↑(0 : ℕ) : ℤ)))) := by
            simp [c', smul_smul]
          have hsucc : ∑ i ∈ Finset.range (U.card + 1),
                c' (i + 1) • cylinderFockMode α ν (-((i + 1 : ℕ) : ℤ)) =
              (∑ i ∈ Finset.range (U.card + 1), c i • cylinderFockMode α ν (-((i + 1 : ℕ) : ℤ))) -
                ∑ i ∈ Finset.range (U.card + 1),
                  μ • (c (i + 1) • cylinderFockMode α ν (-((i + 1 : ℕ) : ℤ))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [c', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
              Nat.add_sub_cancel, sub_smul, smul_smul]
          have hlast : c (U.card + 1) = 0 := hc_zero _ (Nat.lt_succ_self U.card)
          have hright : μ • ∑ i ∈ Finset.range (U.card + 1), c i • cylinderFockMode α ν (-(i : ℤ)) =
              (∑ i ∈ Finset.range (U.card + 1),
                μ • (c (i + 1) • cylinderFockMode α ν (-((i + 1 : ℕ) : ℤ)))) +
                μ • (c 0 • cylinderFockMode α ν (-(↑(0 : ℕ) : ℤ))) := by
            have hpad :
                (∑ i ∈ Finset.range (U.card + 1), c i • cylinderFockMode α ν (-(i : ℤ))) =
                  ∑ i ∈ Finset.range (U.card + 2), c i • cylinderFockMode α ν (-(i : ℤ)) := by
              rw [show U.card + 2 = (U.card + 1) + 1 from rfl,
                Finset.sum_range_succ (n := U.card + 1), hlast, zero_smul, add_zero]
            rw [hpad, Finset.sum_range_succ' (fun i ↦ c i • cylinderFockMode α ν (-(i : ℤ))),
              smul_add, Finset.smul_sum]
          rw [h0, hsucc, hright]; abel
        rw [hsplit, RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
          hF_eq z, Finset.prod_insert ha]
        have hcoe_sum : ∀ (s : Finset ℕ) (g : ℕ → CylinderFockSpace α ν),
            (∑ i ∈ s, g i) z = ∑ i ∈ s, g i z := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp [RKHS.coe_zero]
          | insert j s hj ih =>
              rw [Finset.sum_insert hj, Finset.sum_insert hj, RKHS.coe_add, Pi.add_apply, ih]
        have hsum_eval :
            (∑ i ∈ Finset.range (U.card + 1), c i • cylinderFockMode α ν (-((i + 1 : ℕ) : ℤ))) z =
              Complex.exp (-2 * Real.pi * Complex.I * z) *
                (∑ i ∈ Finset.range (U.card + 1), c i • cylinderFockMode α ν (-(i : ℤ))) z := by
          rw [hcoe_sum, hcoe_sum]
          simp_rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
            cylinderFockMode_neg_succ, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum_eval, hF_eq z]
        dsimp only [μ]; ring
  obtain ⟨c, hc_top, _, hF_eq⟩ := hfin hS.toFinset
  let F : CylinderFockSpace α ν :=
    ∑ i ∈ Finset.range (hS.toFinset.card + 1), c i • cylinderFockMode α ν (-(i : ℤ))
  refine ⟨F, fun h0 ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have hF0 : F = 0 := RKHS.ext fun z ↦ by simpa using congrFun h0 z
    have hinner := congrArg (fun G : CylinderFockSpace α ν ↦
      ⟪cylinderFockMode α ν (-(hS.toFinset.card : ℤ)), G⟫_ℂ) hF0
    rw [inner_zero_right] at hinner
    dsimp only [F] at hinner
    rw [inner_sum, Finset.sum_eq_single hS.toFinset.card] at hinner
    · rw [inner_smul_right, hc_top, one_mul, inner_self_eq_norm_sq_to_K] at hinner
      have hnz : ‖cylinderFockMode α ν (-(hS.toFinset.card : ℤ))‖ = 0 := by
        simpa [sq_eq_zero_iff] using hinner
      exact cylinderFockMode_ne_zero _ (norm_eq_zero.mp hnz)
    · intro i hi hne
      rw [inner_smul_right, inner_cylinderFockMode_of_ne (fun h ↦ hne (by omega)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot
  · rw [show F ζ = _ from hF_eq ζ,
      Finset.prod_eq_zero (hS.mem_toFinset.mpr hζ)
        (sub_self (Complex.exp (-2 * Real.pi * Complex.I * ζ))),
      zero_mul]

/-- Positivity `0 < cylinderInterpDist α ν S z₀` for any finite `S : Set ℂ` and
`z₀ ∉ cylinderLift S`. -/
theorem cylinderInterpDist_pos_of_finite {α ν : ℝ} [Fact (0 < α)] {S : Set ℂ} (hS : S.Finite)
    {z₀ : ℂ} (hz₀ : z₀ ∉ cylinderLift S) : 0 < cylinderInterpDist α ν S z₀ := by
  obtain ⟨F, hF_ne, hF_S⟩ := exists_ne_zero_eq_zero_on_of_finite (α := α) (ν := ν) hS
  exact cylinderInterpDist_pos_of_exists_ne_zero_eq_zero_on hF_ne hF_S hz₀

/-- If `w ∉ Z` and `insert w Z` is interpolating for `CylinderFockSpace α ν`, then there exists a
nonzero `F ∈ CylinderFockSpace α ν` vanishing identically on `Z` (with `F w ≠ 0`). -/
theorem exists_ne_zero_eq_zero_on_of_insert_interpolating {α ν : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} {w : ℂ} (hw : w ∉ Z) (hi : IsCylinderFockInterpolatingSet α ν (insert w Z)) :
    ∃ F : CylinderFockSpace α ν, (F : ℂ → ℂ) ≠ 0 ∧ ∀ ζ ∈ Z, F ζ = 0 := by
  classical
  obtain ⟨_, M, hM⟩ := (isCylinderFockInterpolatingSet_def α ν (insert w Z)).mp hi
  obtain ⟨F, hF_eq, _⟩ := (RKHS.isInterpolatingSet_iff.mp hM).2.2
    (lp.single 2 ⟨w, Set.mem_insert w Z⟩ 1)
  refine ⟨F, fun h0 ↦ ?_, fun ζ hζ ↦ ?_⟩
  · have h1 := hF_eq ⟨w, Set.mem_insert w Z⟩
    dsimp only at h1
    rw [← cylinderFockKernel_def, lp.single_apply, Pi.single_apply, ite_eq_left rfl,
      congrFun h0 w, Pi.zero_apply, zero_div] at h1
    exact zero_ne_one h1
  · have hne : (⟨ζ, Set.mem_insert_of_mem w hζ⟩ : ↥(insert w Z)) ≠ ⟨w, Set.mem_insert w Z⟩ :=
      fun h ↦ hw (by cases h; exact hζ)
    have h1 := hF_eq ⟨ζ, Set.mem_insert_of_mem w hζ⟩
    dsimp only at h1
    rw [← cylinderFockKernel_def, lp.single_apply, Pi.single_eq_of_ne hne,
      div_eq_zero_iff] at h1
    exact h1.resolve_right (Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos ζ).ne')

/-- Positivity `0 < cylinderInterpDist α ν Z z₀` whenever `z₀ ∉ cylinderLift Z` and
`insert z₀ Z` is interpolating. -/
theorem cylinderInterpDist_pos_of_insert_interpolating {α ν : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} {z₀ : ℂ} (hz₀ : z₀ ∉ cylinderLift Z)
    (hi : IsCylinderFockInterpolatingSet α ν (insert z₀ Z)) :
    0 < cylinderInterpDist α ν Z z₀ := by
  obtain ⟨F, hF_ne, hF_Z⟩ := exists_ne_zero_eq_zero_on_of_insert_interpolating
    (fun h ↦ hz₀ (subset_cylinderLift Z h)) hi
  exact cylinderInterpDist_pos_of_exists_ne_zero_eq_zero_on hF_ne hF_Z hz₀

/-- For any `Z ⊆ cylinderStrip` and `z₀ ∈ cylinderStrip \ Z`, `z₀ ∉ cylinderLift Z`. -/
theorem notMem_cylinderLift_of_notMem {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip)
    {z₀ : ℂ} (hz₀_strip : z₀ ∈ cylinderStrip) (hz₀_not : z₀ ∉ Z) :
    z₀ ∉ cylinderLift Z := by
  intro hlift
  obtain ⟨ζ, hζ, k, hwk⟩ := mem_cylinderLift_iff.mp hlift
  have hre := congrArg Complex.re hwk; simp only [add_re, intCast_re] at hre
  have h1 := mem_cylinderStrip_iff.mp hz₀_strip; have h2 := mem_cylinderStrip_iff.mp (hZ_sub hζ)
  have hk1 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
  have hk2 : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
  have hk0 : k = 0 := by omega
  rw [hk0, Int.cast_zero, add_zero] at hwk; exact hz₀_not (hwk ▸ hζ)

private lemma isCylinderSeparated_insert {Z : Set ℂ} (hZ : IsCylinderSeparated Z)
    {z₀ : ℂ} (hz₀_strip : z₀ ∈ cylinderStrip) (hz₀_not : z₀ ∉ Z) :
    IsCylinderSeparated (insert z₀ Z) := by
  classical
  obtain ⟨hZ_sub, δ, hδ, hZ_ud⟩ := (isCylinderSeparated_def Z).mp hZ
  have hZ_udw : Metric.IsUniformlyDiscreteWith δ (cylinderLift Z) := ⟨hδ, hZ_ud⟩
  have hz₀_not_lift : z₀ ∉ cylinderLift Z := notMem_cylinderLift_of_notMem hZ_sub hz₀_strip hz₀_not
  have hS_fin : (cylinderLift Z ∩ Metric.closedBall z₀ 1).Finite :=
    isFinite_inter_of_isCompact_of_isUniformlyDiscreteWith hZ_udw (isCompact_closedBall z₀ 1)
  let S : Finset ℂ := hS_fin.toFinset
  let r : ℝ := if hS : S.Nonempty then min (1 / 2) (S.inf' hS (fun ζ ↦ dist z₀ ζ)) else 1 / 2
  have hr_pos : 0 < r := by
    dsimp only [r]
    split_ifs with hS
    · refine lt_min (by norm_num) ((Finset.lt_inf'_iff hS).mpr fun ζ hζ ↦ ?_)
      have hζ_mem : ζ ∈ cylinderLift Z := (hS_fin.mem_toFinset.mp hζ).1
      exact dist_pos.mpr fun heq ↦ hz₀_not_lift (heq ▸ hζ_mem)
    · norm_num
  have hr_le : ∀ ζ ∈ cylinderLift Z, r ≤ dist z₀ ζ := by
    intro ζ hζ
    by_cases hball : ζ ∈ Metric.closedBall z₀ 1
    · have hζS : ζ ∈ S := hS_fin.mem_toFinset.mpr ⟨hζ, hball⟩
      have hSne : S.Nonempty := ⟨ζ, hζS⟩
      dsimp only [r]; rw [dite_eq_left hSne]
      exact (min_le_right _ _).trans (Finset.inf'_le (fun u ↦ dist z₀ u) hζS)
    · have hlt1 : (1 : ℝ) < dist z₀ ζ := by
        simpa [Metric.mem_closedBall, dist_comm, not_le] using hball
      have hr_half : r ≤ 1 / 2 := by
        dsimp only [r]; split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      linarith
  refine (isCylinderSeparated_def _).mpr ⟨insert_subset hz₀_strip hZ_sub, min δ (min r (1 / 2)),
    by positivity, fun u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩
  obtain ⟨w₁, hw₁, k₁, rfl⟩ := mem_cylinderLift_iff.mp hu₁
  obtain ⟨w₂, hw₂, k₂, rfl⟩ := mem_cylinderLift_iff.mp hu₂
  rcases mem_insert_iff.mp hw₁ with hw₁₀ | hw₁Z <;> rcases mem_insert_iff.mp hw₂ with hw₂₀ | hw₂Z
  · have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [hw₁₀, hw₂₀, h])
    have h1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    calc (1 / 2 : ℝ) ≤ 1 := by norm_num
      _ ≤ |((k₁ - k₂ : ℤ) : ℝ)| := h1
      _ = |((w₁ + (k₁ : ℂ)) - (w₂ + (k₂ : ℂ))).re| := by congr 1; simp [hw₁₀, hw₂₀]
      _ ≤ dist (w₁ + (k₁ : ℂ)) (w₂ + (k₂ : ℂ)) := by
            rw [dist_eq_norm]; exact Complex.abs_re_le_norm _
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    have hζ : w₂ + ((k₂ - k₁ : ℤ) : ℂ) ∈ cylinderLift Z :=
      mem_cylinderLift_iff.mpr ⟨w₂, hw₂Z, k₂ - k₁, rfl⟩
    refine (hr_le _ hζ).trans_eq ?_
    rw [hw₁₀, dist_eq_norm, dist_eq_norm]; congr 1; push_cast; ring
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    have hζ : w₁ + ((k₁ - k₂ : ℤ) : ℂ) ∈ cylinderLift Z :=
      mem_cylinderLift_iff.mpr ⟨w₁, hw₁Z, k₁ - k₂, rfl⟩
    refine (hr_le _ hζ).trans_eq ?_
    rw [hw₂₀, dist_eq_norm, dist_eq_norm, norm_sub_rev]; congr 1; push_cast; ring
  · exact (min_le_left _ _).trans
      (hZ_ud (mem_cylinderLift_iff.mpr ⟨w₁, hw₁Z, k₁, rfl⟩)
        (mem_cylinderLift_iff.mpr ⟨w₂, hw₂Z, k₂, rfl⟩) hne)

private lemma cylinderUpperBeurlingDensity_insert_le {Z : Set ℂ} (hZ : HasBoundedStripCounts Z)
    (z₀ : ℂ) (hz₀ : z₀ ∈ cylinderStrip) :
    cylinderUpperBeurlingDensity (insert z₀ Z) ≤ cylinderUpperBeurlingDensity Z := by
  have hZ_ins : HasBoundedStripCounts (insert z₀ Z) := by
    obtain ⟨hZ_sub, K, hK⟩ := (hasBoundedStripCounts_def Z).mp hZ
    refine (hasBoundedStripCounts_def (insert z₀ Z)).mpr ⟨insert_subset hz₀ hZ_sub, K + 1,
      fun w hw ↦ ?_⟩
    have hfin := (hK w hw).1.insert z₀
    have hsub : insert z₀ Z ∩ stripRect w 1 ⊆ insert z₀ (Z ∩ stripRect w 1) := by
      intro u hu; rcases mem_insert_iff.mp hu.1 with rfl | huZ
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨huZ, hu.2⟩
    refine ⟨hfin.subset hsub, ?_⟩
    exact (Set.ncard_le_ncard hsub hfin).trans
      ((Set.ncard_insert_le z₀ (Z ∩ stripRect w 1)).trans (Nat.add_le_add_right (hK w hw).2 1))
  have hcount : ∀ r : ℝ, 0 < r →
      (cylinderMaxRectCount (insert z₀ Z) r : ℝ) / r ≤
        (cylinderMaxRectCount Z r : ℝ) / r + 1 / r := fun r hr ↦ by
    have hle : cylinderMaxRectCount (insert z₀ Z) r ≤ cylinderMaxRectCount Z r + 1 := by
      refine (cylinderMaxRectCount_le_iff hZ_ins hr).mpr fun w hw ↦ ?_
      have hsub : insert z₀ Z ∩ stripRect w r ⊆ insert z₀ (Z ∩ stripRect w r) := by
        intro u hu; rcases mem_insert_iff.mp hu.1 with rfl | huZ
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ ⟨huZ, hu.2⟩
      exact (Set.ncard_le_ncard hsub ((hZ.finite_inter_stripRect w r).insert z₀)).trans
        ((Set.ncard_insert_le z₀ _).trans
          (Nat.add_le_add_right (ncard_le_cylinderMaxRectCount hZ hr hw) 1))
    calc (cylinderMaxRectCount (insert z₀ Z) r : ℝ) / r
        ≤ ((cylinderMaxRectCount Z r + 1 : ℕ) : ℝ) / r :=
          div_le_div_of_nonneg_right (by exact_mod_cast hle) hr.le
      _ = (cylinderMaxRectCount Z r : ℝ) / r + 1 / r := by push_cast; rw [add_div]
  have hb_Z : IsBoundedUnder (· ≤ ·) atTop (fun r : ℝ ↦ (cylinderMaxRectCount Z r : ℝ) / r) := by
    obtain ⟨C, _, hC⟩ := hZ.exists_ratio_bound_on_Ici_one
    exact isBoundedUnder_of_eventually_le (a := C) ((eventually_ge_atTop 1).mono hC)
  have hb_Z_ge : IsBoundedUnder (· ≥ ·) atTop
      (fun r : ℝ ↦ (cylinderMaxRectCount (insert z₀ Z) r : ℝ) / r) :=
    isBoundedUnder_of_eventually_ge (a := 0)
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ div_nonneg (Nat.cast_nonneg _) (by linarith))
  rw [cylinderUpperBeurlingDensity_def, cylinderUpperBeurlingDensity_def]
  refine le_of_forall_gt_imp_ge_of_dense fun B hB ↦ ?_
  set L := limsup (fun r : ℝ ↦ (cylinderMaxRectCount Z r : ℝ) / r) atTop
  set ε : ℝ := (B - L) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have h1 : ∀ᶠ r in atTop, (cylinderMaxRectCount Z r : ℝ) / r < B - ε :=
    eventually_lt_of_limsup_lt (by dsimp only [ε]; linarith) hb_Z
  have h2 : ∀ᶠ r : ℝ in atTop, 1 / r < ε := by
    filter_upwards [eventually_gt_atTop (1 / ε)] with r hr
    have hr0 : 0 < r := lt_trans (by positivity) hr
    rw [div_lt_iff₀ hr0]
    calc (1 : ℝ) = ε * (1 / ε) := by field_simp
      _ < ε * r := mul_lt_mul_of_pos_left hr hε
  refine limsup_le_of_le hb_Z_ge.isCobounded_flip ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), h1, h2] with r hr h1r h2r
  exact (hcount r hr).trans (by linarith)

/-- **Repaired Lemma 8 (`L1449`–`L1462`, `\label{lem-sup}`) — non-uniqueness**: every separated
set `Z` with subcritical upper Beurling density `D⁺(Z) < α / π` is not a set of uniqueness for
`CylinderFockSpace α ν`. -/
theorem IsCylinderFockInterpolatingSet.exists_ne_zero_eq_zero_on_of_upperBeurlingDensity_lt
    {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ} (hZ_sep : IsCylinderSeparated Z)
    (hdens : cylinderUpperBeurlingDensity Z < α / Real.pi) :
    ∃ F : CylinderFockSpace α ν, (F : ℂ → ℂ) ≠ 0 ∧ ∀ ζ ∈ Z, F ζ = 0 := by
  classical
  have hex_notin : ∃ z₀ ∈ cylinderStrip, z₀ ∉ Z := by
    by_contra hall; push Not at hall
    have hbox : cylinderStrip ∩ {z : ℂ | |z.im| ≤ 1} ⊆ Z ∩ stripRect 0 2 := by
      intro z ⟨hzs, hzim⟩
      have ha := abs_le.mp (show |z.im| ≤ 1 from hzim)
      refine ⟨hall z hzs, mem_stripRect_iff.mpr ⟨hzs, ?_, ?_⟩⟩ <;> simp <;> linarith [ha.1, ha.2]
    have himg : (fun x : ℝ ↦ (x : ℂ)) '' Ico (0 : ℝ) 1 ⊆
        cylinderStrip ∩ {z : ℂ | |z.im| ≤ 1} := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨mem_cylinderStrip_iff.mpr ⟨by simp [hx.1], by simp [hx.2]⟩, by simp⟩
    have hinf : ((fun x : ℝ ↦ (x : ℂ)) '' Ico (0 : ℝ) 1).Infinite :=
      (Set.Ico_infinite (a := (0 : ℝ)) (b := 1) zero_lt_one).image
        (fun _ _ _ _ h ↦ Complex.ofReal_inj.mp h)
    exact hinf (((hZ_sep.hasBoundedStripCounts.finite_inter_stripRect 0 2).subset hbox).subset himg)
  obtain ⟨z₀, hz₀_strip, hz₀_not⟩ := hex_notin
  have hins_sep := isCylinderSeparated_insert hZ_sep hz₀_strip hz₀_not
  have hins_dens : cylinderUpperBeurlingDensity (insert z₀ Z) < α / Real.pi :=
    (cylinderUpperBeurlingDensity_insert_le hZ_sep.hasBoundedStripCounts z₀ hz₀_strip).trans_lt
      hdens
  have hins_int := IsCylinderFockInterpolatingSet.of_upperBeurlingDensity_lt
    hins_sep hins_dens (ν := ν)
  exact exists_ne_zero_eq_zero_on_of_insert_interpolating hz₀_not hins_int

/-- **Repaired Lemma 8 (`L1449`–`L1462`, `\label{lem-sup}`) — positivity of `ϱ_2(z₀, Z)`**: if
`Z` is cylindrically separated with `D⁺(Z) < α / π` and `z₀ ∉ cylinderLift Z`, then
`0 < cylinderInterpDist α ν Z z₀`. -/
theorem cylinderInterpDist_pos_of_upperBeurlingDensity_lt {α ν : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} (hZ_sep : IsCylinderSeparated Z)
    (hdens : cylinderUpperBeurlingDensity Z < α / Real.pi) {z₀ : ℂ} (hz₀ : z₀ ∉ cylinderLift Z) :
    0 < cylinderInterpDist α ν Z z₀ := by
  obtain ⟨F, hF_ne, hF_Z⟩ :=
    IsCylinderFockInterpolatingSet.exists_ne_zero_eq_zero_on_of_upperBeurlingDensity_lt
      (ν := ν) hZ_sep hdens
  exact cylinderInterpDist_pos_of_exists_ne_zero_eq_zero_on hF_ne hF_Z hz₀

end Papers.arxiv_2412_21094
