/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenguo Liang, Zhengce Zhang, "A priori
   estimates and Liouville-type theorems for the semilinear parabolic equations involving the
   nonlinear gradient source", arXiv:2408.02893, https://arxiv.org/abs/2408.02893, DOI:
   https://doi.org/10.1007/s00526-024-02907-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Papers.arxiv_2408_02893.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2408_02893.IntegralBernstein
import Papers.arxiv_2408_02893.IntegralBernsteinIdentities
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Pointwise Young Inequalities and Time-Derivative Estimate (`arXiv:2408.02893v1`)

This module collects the pointwise weighted Young inequalities (`\eqref{M2-u2q}`–`\eqref{phi-u-p+1}`
and `\eqref{iint v_t}`) and the `∬ φ v_t²` integral bound (`\eqref{int-phi-t}`) used to prove
Lemma `u^2p+nabu` in `IntegralLiouville.lean`.

## Main declarations

* `Papers.arxiv_2408_02893.exists_k_integral_signs`: existence of `k < 0`, `k ≠ -1` giving
  `α > 0`, `δ > 0`, `β < 0` when `1 < p < p_B`.
* `Papers.arxiv_2408_02893.pt_M2_g2q`, `Papers.arxiv_2408_02893.pt_grad_cube`,
  `Papers.arxiv_2408_02893.pt_grad_vp`, `Papers.arxiv_2408_02893.pt_sq_term`,
  `Papers.arxiv_2408_02893.pt_vt_grad`, `Papers.arxiv_2408_02893.pt_grad_fθ`,
  `Papers.arxiv_2408_02893.pt_M_gq1`, `Papers.arxiv_2408_02893.pt_dt_phi_vp1`: pointwise
  Young estimates for Section 3.
* `Papers.arxiv_2408_02893.bound_vt_integral`: space-time integral estimate `\eqref{int-phi-t}`
  for `∬ φ v_t²`.

## Source correspondence

* `main.tex` (`arXiv:2408.02893v1`):
  * Step 1 coefficient choice (`main.tex:914-920`): `exists_k_integral_signs`.
  * Step 2 pointwise Young bounds (`main.tex:933-1008`): `pt_*`.
  * Estimate `\eqref{int-phi-t}` (`main.tex:1018-1040`): `bound_vt_integral`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff Gradient InnerProductSpace Laplacian

namespace Papers.arxiv_2408_02893

section CutoffVanishing

private lemma φ_ev_zero_t {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    φ x =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
  Filter.eventually_of_mem ((continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport (Function.uncurry φ)).isOpen_compl.mem_nhds h))
    fun s hs ↦ φ_eq_zero_of_notMem x s hs

private lemma φ_ev_zero_x {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    (fun y ↦ φ y t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
  Filter.eventually_of_mem ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    ((isClosed_tsupport (Function.uncurry φ)).isOpen_compl.mem_nhds h))
    fun y hy ↦ φ_eq_zero_of_notMem y t hy

private lemma deriv_φ_eq_zero_of_notMem {E : Type*} [TopologicalSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : deriv (φ x) t = 0 := by
  simpa using (φ_ev_zero_t x t h).deriv_eq

private lemma gradient_φ_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ → ℝ}
    (x : E) (t : ℝ) (h : (x, t) ∉ tsupport (Function.uncurry φ)) :
    gradient (fun y ↦ φ y t) x = 0 := by
  simp [gradient, (φ_ev_zero_x x t h).fderiv_eq]

end CutoffVanishing

section IntegralSignsAndTools

theorem exists_k_integral_signs {N : ℕ} (hN : 0 < N) {p : ℝ} (hp : 1 < p)
    (hpB : BidautVeronLt N p) :
    ∃ k : ℝ, k < 0 ∧ k ≠ -1 ∧
      0 < -((N : ℝ) - 1) / (N : ℝ) * k ^ 2 - k ∧
      0 < -(k / p) * (((N : ℝ) + 2) / (N : ℝ)) - ((N : ℝ) - 1) / (N : ℝ) ∧
      ((N : ℝ) + 2) / (N : ℝ) * k < 0 := by
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp0 : 0 < p := zero_lt_one.trans hp
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hN1 | hN1
  · subst hN1
    refine ⟨-(1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_, by norm_num⟩
    push_cast; ring_nf; positivity
  · have hN_gt1 : (1 : ℝ) < N := by exact_mod_cast hN1
    have hNm1 : (0 : ℝ) < (N : ℝ) - 1 := sub_pos.mpr hN_gt1
    have hp_lt : p < (N : ℝ) * ((N : ℝ) + 2) / ((N : ℝ) - 1) ^ 2 :=
      (bidautVeronLt_of_one_lt hN1 p).mp hpB
    let a : ℝ := p * ((N : ℝ) - 1) / ((N : ℝ) + 2)
    let b : ℝ := (N : ℝ) / ((N : ℝ) - 1)
    have ha_pos : 0 < a := by positivity
    have hab : a < b := by
      rw [div_lt_div_iff₀ (by positivity) hNm1]
      have hmul : p * ((N : ℝ) - 1) ^ 2 < (N : ℝ) * ((N : ℝ) + 2) :=
        (lt_div_iff₀ (sq_pos_of_pos hNm1)).mp hp_lt
      nlinarith
    have hb1 : 1 < b := (one_lt_div hNm1).mpr (by linarith)
    let r0 : ℝ := (a + b) / 2
    let r : ℝ := if r0 = 1 then (1 + b) / 2 else r0
    have hr_gt_a : a < r := by
      dsimp only [r, r0]; split_ifs with h <;> linarith
    have hr_lt_b : r < b := by
      dsimp only [r, r0]; split_ifs <;> linarith
    have hr_ne_one : r ≠ 1 := by
      dsimp only [r]; split_ifs with h
      · linarith
      · exact h
    have hr_pos : 0 < r := ha_pos.trans hr_gt_a
    refine ⟨-r, by linarith, fun h ↦ hr_ne_one (by linarith), ?_, ?_, ?_⟩
    · have h1 : ((N : ℝ) - 1) / (N : ℝ) * r < 1 := by
        calc ((N : ℝ) - 1) / (N : ℝ) * r < ((N : ℝ) - 1) / (N : ℝ) * b :=
              mul_lt_mul_of_pos_left hr_lt_b (by positivity)
          _ = 1 := by dsimp [b]; field_simp [hNp.ne', hNm1.ne']
      have heq : -((N : ℝ) - 1) / (N : ℝ) * (-r) ^ 2 - -r =
          r * (1 - ((N : ℝ) - 1) / (N : ℝ) * r) := by ring
      rw [heq]; exact mul_pos hr_pos (sub_pos.mpr h1)
    · have h1 : p * ((N : ℝ) - 1) < r * ((N : ℝ) + 2) := (div_lt_iff₀ (by positivity)).mp hr_gt_a
      have heq : -(-r / p) * (((N : ℝ) + 2) / (N : ℝ)) - ((N : ℝ) - 1) / (N : ℝ) =
          (r * ((N : ℝ) + 2) - p * ((N : ℝ) - 1)) / (p * (N : ℝ)) := by
        field_simp [hNp.ne', hp0.ne']
      rw [heq]; exact div_pos (sub_pos.mpr h1) (by positivity)
    · exact mul_neg_of_pos_of_neg (by positivity) (by linarith)

theorem setIntegral_time_space_le_add_const {N : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩ_lt : volume Ω < ⊤)
    {I : Set ℝ} (hI : IsOpen I) (hI_lt : volume I < ⊤)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hφ_cpt : HasCompactSupport (Function.uncurry φ))
    (hφ_supp : tsupport (Function.uncurry φ) ⊆ Ω ×ˢ I)
    {F G : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (C : ℝ)
    (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I))
    (hG : ContinuousOn (Function.uncurry G) (Ω ×ˢ I))
    (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0)
    (hG0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → G x t = 0)
    (hFG : ∀ x ∈ Ω, ∀ t ∈ I, F x t ≤ G x t + C) :
    (∫ t in I, ∫ x in Ω, F x t) ≤
      (∫ t in I, ∫ x in Ω, G x t) + (volume I).toReal * ((volume Ω).toReal * C) := by
  have hF_int := prod_integrable_of_φ hΩ hI hφ_cpt hφ_supp hF hF0
  have hG_int := prod_integrable_of_φ hΩ hI hφ_cpt hφ_supp hG hG0
  have hC_int : Integrable (fun _ : ℝ ↦ (volume Ω).toReal * C) (volume.restrict I) :=
    integrableOn_const hI_lt.ne
  have hslice : ∀ t ∈ I, (∫ x in Ω, F x t) ≤ (∫ x in Ω, G x t) + (volume Ω).toReal * C := by
    intro t ht
    have hFx : Integrable (fun x ↦ F x t) (volume.restrict Ω) := by
      have hc : Continuous fun x ↦ F x t := by
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ Ω
        · exact (hF.continuousAt ((hΩ.prod hI).mem_nhds ⟨hx, ht⟩)).comp
            (continuous_id.prodMk continuous_const).continuousAt
        · exact continuousAt_const.congr (Filter.eventually_of_mem
            (((isClosed_tsupport _).isOpen_compl.preimage
              (continuous_id.prodMk continuous_const)).mem_nhds fun h ↦ hx (hφ_supp h).1)
            fun y hy ↦ (hF0 y t hy).symm)
      exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (hφ_cpt.isCompact.image continuous_fst) fun x hx ↦ by
          by_contra hnot; exact hx (hF0 x t fun h ↦ hnot ⟨(x, t), h, rfl⟩))).integrableOn
    have hGx : Integrable (fun x ↦ G x t) (volume.restrict Ω) := by
      have hc : Continuous fun x ↦ G x t := by
        rw [continuous_iff_continuousAt]; intro x
        by_cases hx : x ∈ Ω
        · exact (hG.continuousAt ((hΩ.prod hI).mem_nhds ⟨hx, ht⟩)).comp
            (continuous_id.prodMk continuous_const).continuousAt
        · exact continuousAt_const.congr (Filter.eventually_of_mem
            (((isClosed_tsupport _).isOpen_compl.preimage
              (continuous_id.prodMk continuous_const)).mem_nhds fun h ↦ hx (hφ_supp h).1)
            fun y hy ↦ (hG0 y t hy).symm)
      exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        (hφ_cpt.isCompact.image continuous_fst) fun x hx ↦ by
          by_contra hnot; exact hx (hG0 x t fun h ↦ hnot ⟨(x, t), h, rfl⟩))).integrableOn
    have hGC : Integrable (fun x ↦ G x t + C) (volume.restrict Ω) :=
      hGx.add (integrableOn_const hΩ_lt.ne)
    refine (setIntegral_mono_on hFx hGC hΩ.measurableSet fun x hx ↦ hFG x hx t ht).trans_eq ?_
    rw [integral_add hGx (integrableOn_const hΩ_lt.ne), setIntegral_const, smul_eq_mul,
      Measure.real]
  have hle := setIntegral_mono_on (hF_int.integrableOn (s := I))
    ((hG_int.integrableOn (s := I)).add hC_int) hI.measurableSet hslice
  have hrhs : (∫ t in I, ((fun t ↦ ∫ x in Ω, G x t) + fun _ : ℝ ↦ (volume Ω).toReal * C) t) =
      (∫ t in I, ∫ x in Ω, G x t) + (volume I).toReal * ((volume Ω).toReal * C) := by
    change (∫ t in I, (∫ x in Ω, G x t) + (volume Ω).toReal * C) = _
    rw [integral_add (hG_int.integrableOn (s := I)) hC_int, setIntegral_const, smul_eq_mul,
      Measure.real]
  exact hle.trans_eq hrhs

theorem rpow_le_rpow_of_le_one {a r s : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr : 0 < r) (hrs : r ≤ s) : a ^ s ≤ a ^ r := by
  rcases eq_or_lt_of_le ha0 with rfl | hap
  · rw [Real.zero_rpow (hr.trans_le hrs).ne', Real.zero_rpow hr.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hap ha1 hrs

end IntegralSignsAndTools

section PointwiseYoungBounds

theorem pt_M2_g2q {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C > 0, ∀ {v g M : ℝ}, 0 < v → 0 ≤ g → 0 ≤ M →
      M ^ 2 * g ^ (2 * (2 * p / (p + 1))) ≤
        ε * v ^ (2 * p) + C * M ^ (2 * (p + 1) / p) * (v ^ (-2 : ℝ) * g ^ 4) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have hr : 1 < (p + 1 : ℝ) := by linarith
  obtain ⟨C, hC, hy⟩ := exists_young_rpow_eps hr hε
  refine ⟨C, hC, fun {v g M} hv hg hM ↦ ?_⟩
  let q : ℝ := 2 * p / (p + 1)
  have hconj : (p + 1) / (p + 1 - 1) = (p + 1) / p := by ring
  let a : ℝ := v ^ (2 * p / (p + 1))
  let b : ℝ := M ^ 2 * (v ^ (-(2 * p / (p + 1))) * g ^ (2 * q))
  have ha0 : 0 ≤ a := Real.rpow_nonneg hv.le _
  have hb0 : 0 ≤ b := mul_nonneg (sq_nonneg M) (mul_nonneg (Real.rpow_nonneg hv.le _)
    (Real.rpow_nonneg hg _))
  have hab : a * b = M ^ 2 * g ^ (2 * q) := by
    calc a * b = M ^ 2 * (v ^ (2 * p / (p + 1)) * v ^ (-(2 * p / (p + 1)))) * g ^ (2 * q) := by
          dsimp only [a, b]; ring
      _ = M ^ 2 * g ^ (2 * q) := by
          rw [← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero, mul_one]
  have ha_pow : a ^ (p + 1) = v ^ (2 * p) := by
    dsimp only [a]; rw [← Real.rpow_mul hv.le]; congr 1; field_simp [hp1]
  have hb_pow : b ^ ((p + 1) / (p + 1 - 1)) =
      M ^ (2 * (p + 1) / p) * (v ^ (-2 : ℝ) * g ^ 4) := by
    dsimp only [b]; rw [hconj]
    have hM2 : (M ^ 2) ^ ((p + 1) / p) = M ^ (2 * (p + 1) / p) := by
      rw [← Real.rpow_natCast M 2, ← Real.rpow_mul hM]; congr 1; push_cast; ring
    have hv2 : (v ^ (-(2 * p / (p + 1)))) ^ ((p + 1) / p) = v ^ (-2 : ℝ) := by
      rw [← Real.rpow_mul hv.le]; congr 1; field_simp [hp1, (zero_lt_one.trans hp).ne']
    have hg4 : (g ^ (2 * q)) ^ ((p + 1) / p) = g ^ 4 := by
      rw [← Real.rpow_mul hg, show 2 * q * ((p + 1) / p) = ((4 : ℕ) : ℝ) by
        dsimp [q]; field_simp [hp1, (zero_lt_one.trans hp).ne']; norm_num, Real.rpow_natCast]
    rw [Real.mul_rpow (sq_nonneg M) (mul_nonneg (Real.rpow_nonneg hv.le _)
      (Real.rpow_nonneg hg _)), Real.mul_rpow (Real.rpow_nonneg hv.le _)
      (Real.rpow_nonneg hg _), hM2, hv2, hg4]
  have hy0 := hy ha0 hb0
  rw [hab, ha_pow, hb_pow] at hy0
  exact hy0.trans_eq (by ring)

theorem pt_grad_cube {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C > 0, ∀ {φ v g cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ (-1 : ℝ) * g ^ 3 ≤
        ε * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε * (φ * v ^ (2 * p)) + C * cR ^ (4 * p / (p - 1)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨C₁, hC₁, hy1⟩ := exists_young_rpow_eps (by norm_num : (1 : ℝ) < 4 / 3) hε
  obtain ⟨C₂, hC₂, hy2⟩ := exists_young_rpow_eps hp (div_pos hε hC₁)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun {φ v g cR} hφ0 hv hg hcR ↦ ?_⟩
  rcases eq_or_lt_of_le hφ0 with rfl | hφp
  · rw [Real.zero_rpow (by positivity : (3 * p + 1) / (4 * p) ≠ 0), mul_zero, zero_mul, zero_mul]
    positivity
  have heq1 : cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ (-1 : ℝ) * g ^ 3 =
      (φ ^ (3 / 4 : ℝ) * v ^ (-3 / 2 : ℝ) * g ^ 3) *
        (cR * φ ^ (1 / (4 * p)) * v ^ (1 / 2 : ℝ)) := by
    have hφe : φ ^ (3 / 4 : ℝ) * φ ^ (1 / (4 * p)) = φ ^ ((3 * p + 1) / (4 * p)) := by
      rw [← Real.rpow_add hφp]; congr 1; field_simp [hp0]
    have hve : v ^ (-3 / 2 : ℝ) * v ^ (1 / 2 : ℝ) = v ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hv]; congr 1; ring
    calc cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ (-1 : ℝ) * g ^ 3
        = cR * (φ ^ (3 / 4 : ℝ) * φ ^ (1 / (4 * p))) *
            (v ^ (-3 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) * g ^ 3 := by rw [hφe, hve]
      _ = _ := by ring
  have hs1 : (φ ^ (3 / 4 : ℝ) * v ^ (-3 / 2 : ℝ) * g ^ 3) ^ (4 / 3 : ℝ) =
      φ * v ^ (-2 : ℝ) * g ^ 4 := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hφ0 _) (Real.rpow_nonneg hv.le _))
        (pow_nonneg hg 3),
      Real.mul_rpow (Real.rpow_nonneg hφ0 _) (Real.rpow_nonneg hv.le _),
      ← Real.rpow_mul hφ0, ← Real.rpow_mul hv.le,
      ← Real.rpow_natCast g 3, ← Real.rpow_mul hg]
    norm_num
  have h1 := hy1 (a := φ ^ (3 / 4 : ℝ) * v ^ (-3 / 2 : ℝ) * g ^ 3)
    (b := cR * φ ^ (1 / (4 * p)) * v ^ (1 / 2 : ℝ)) (by positivity) (by positivity)
  rw [← heq1, hs1, show (4 / 3 : ℝ) / (4 / 3 - 1) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] at h1
  have hs2 : (cR * φ ^ (1 / (4 * p)) * v ^ (1 / 2 : ℝ)) ^ 4 =
      (φ ^ (1 / p) * v ^ 2) * cR ^ 4 := by
    have hφ4 : (φ ^ (1 / (4 * p))) ^ 4 = φ ^ (1 / p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hφ0]; congr 1; push_cast; field_simp [hp0]
    have hv4 : (v ^ (1 / 2 : ℝ)) ^ 4 = v ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le]; norm_num
    calc (cR * φ ^ (1 / (4 * p)) * v ^ (1 / 2 : ℝ)) ^ 4
        = cR ^ 4 * (φ ^ (1 / (4 * p))) ^ 4 * (v ^ (1 / 2 : ℝ)) ^ 4 := by ring
      _ = (φ ^ (1 / p) * v ^ 2) * cR ^ 4 := by rw [hφ4, hv4]; ring
  have h2 := hy2 (a := φ ^ (1 / p) * v ^ 2) (b := cR ^ 4)
    (by positivity : 0 ≤ φ ^ (1 / p) * v ^ 2) (pow_nonneg hcR 4)
  have hs3 : (φ ^ (1 / p) * v ^ 2) ^ p = φ * v ^ (2 * p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hφ0 _) (sq_nonneg v), ← Real.rpow_mul hφ0,
      one_div_mul_cancel hp0, Real.rpow_one, ← Real.rpow_natCast v 2, ← Real.rpow_mul hv.le]
    congr 1
  have hs4 : (cR ^ 4) ^ (p / (p - 1)) = cR ^ (4 * p / (p - 1)) := by
    rw [← Real.rpow_natCast cR 4, ← Real.rpow_mul hcR]; congr 1; push_cast; ring
  rw [hs3, hs4] at h2
  have h3 : C₁ * (cR * φ ^ (1 / (4 * p)) * v ^ (1 / 2 : ℝ)) ^ 4 ≤
      ε * (φ * v ^ (2 * p)) + (C₁ * C₂) * cR ^ (4 * p / (p - 1)) := by
    rw [hs2]
    calc C₁ * ((φ ^ (1 / p) * v ^ 2) * cR ^ 4)
        ≤ C₁ * ((ε / C₁) * (φ * v ^ (2 * p)) + C₂ * cR ^ (4 * p / (p - 1))) :=
          mul_le_mul_of_nonneg_left h2 hC₁.le
      _ = ε * (φ * v ^ (2 * p)) + (C₁ * C₂) * cR ^ (4 * p / (p - 1)) := by
          field_simp [hC₁.ne']
  linarith

theorem pt_grad_vp {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C > 0, ∀ {φ v g cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ p * g ≤
        ε * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε * (φ * v ^ (2 * p)) + C * cR ^ (4 * p / (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have h2p1_pos : 0 < 2 * p + 1 := by linarith
  have hr2 : 1 < (3 * p) / (2 * p + 1) := (one_lt_div h2p1_pos).mpr (by linarith)
  obtain ⟨C₁, hC₁, hy1⟩ := exists_young_rpow_eps (by norm_num : (1 : ℝ) < 4) hε
  obtain ⟨C₂, hC₂, hy2⟩ := exists_young_rpow_eps hr2 (div_pos hε hC₁)
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun {φ v g cR} hφ0 hv hg hcR ↦ ?_⟩
  rcases eq_or_lt_of_le hφ0 with rfl | hφp
  · rw [Real.zero_rpow (by positivity : (3 * p + 1) / (4 * p) ≠ 0), mul_zero, zero_mul, zero_mul]
    positivity
  have heq1 : cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ p * g =
      (φ ^ (1 / 4 : ℝ) * v ^ (-1 / 2 : ℝ) * g) *
        (cR * φ ^ ((2 * p + 1) / (4 * p)) * v ^ (p + 1 / 2)) := by
    have hφe : φ ^ (1 / 4 : ℝ) * φ ^ ((2 * p + 1) / (4 * p)) = φ ^ ((3 * p + 1) / (4 * p)) := by
      rw [← Real.rpow_add hφp]; congr 1; field_simp [hp0]; ring
    have hve : v ^ (-1 / 2 : ℝ) * v ^ (p + 1 / 2) = v ^ p := by
      rw [← Real.rpow_add hv]; congr 1; ring
    calc cR * φ ^ ((3 * p + 1) / (4 * p)) * v ^ p * g
        = cR * (φ ^ (1 / 4 : ℝ) * φ ^ ((2 * p + 1) / (4 * p))) *
            (v ^ (-1 / 2 : ℝ) * v ^ (p + 1 / 2)) * g := by rw [hφe, hve]
      _ = _ := by ring
  have hs1 : (φ ^ (1 / 4 : ℝ) * v ^ (-1 / 2 : ℝ) * g) ^ (4 : ℝ) = φ * v ^ (-2 : ℝ) * g ^ 4 := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hφ0 _) (Real.rpow_nonneg hv.le _)) hg,
      Real.mul_rpow (Real.rpow_nonneg hφ0 _) (Real.rpow_nonneg hv.le _),
      ← Real.rpow_mul hφ0, ← Real.rpow_mul hv.le, ← Real.rpow_natCast g 4]
    norm_num
  have h1 := hy1 (a := φ ^ (1 / 4 : ℝ) * v ^ (-1 / 2 : ℝ) * g)
    (b := cR * φ ^ ((2 * p + 1) / (4 * p)) * v ^ (p + 1 / 2)) (by positivity) (by positivity)
  rw [← heq1, hs1, show (4 : ℝ) / (4 - 1) = 4 / 3 by norm_num] at h1
  have hs2 : (cR * φ ^ ((2 * p + 1) / (4 * p)) * v ^ (p + 1 / 2)) ^ (4 / 3 : ℝ) =
      (φ ^ ((2 * p + 1) / (3 * p)) * v ^ ((4 * p + 2) / 3)) * cR ^ (4 / 3 : ℝ) := by
    rw [Real.mul_rpow (mul_nonneg hcR (Real.rpow_nonneg hφ0 _)) (Real.rpow_nonneg hv.le _),
      Real.mul_rpow hcR (Real.rpow_nonneg hφ0 _), ← Real.rpow_mul hφ0, ← Real.rpow_mul hv.le]
    have e1 : (2 * p + 1) / (4 * p) * (4 / 3) = (2 * p + 1) / (3 * p) := by
      field_simp [hp0]
    have e2 : (p + 1 / 2) * (4 / 3) = (4 * p + 2) / 3 := by ring
    rw [e1, e2]; ring
  have hconj : (3 * p / (2 * p + 1)) / (3 * p / (2 * p + 1) - 1) = 3 * p / (p - 1) := by
    rw [show 3 * p / (2 * p + 1) - 1 = (p - 1) / (2 * p + 1) by field_simp [h2p1_pos.ne']; ring]
    field_simp [hp1, h2p1_pos.ne']
  have hs3 : (φ ^ ((2 * p + 1) / (3 * p)) * v ^ ((4 * p + 2) / 3)) ^ (3 * p / (2 * p + 1)) =
      φ * v ^ (2 * p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hφ0 _) (Real.rpow_nonneg hv.le _),
      ← Real.rpow_mul hφ0, ← Real.rpow_mul hv.le]
    have e1 : (2 * p + 1) / (3 * p) * (3 * p / (2 * p + 1)) = 1 := by
      field_simp [hp0, h2p1_pos.ne']
    have e2 : (4 * p + 2) / 3 * (3 * p / (2 * p + 1)) = 2 * p := by
      field_simp [h2p1_pos.ne']; ring
    rw [e1, e2, Real.rpow_one]
  have hs4 : (cR ^ (4 / 3 : ℝ)) ^ (3 * p / (p - 1)) = cR ^ (4 * p / (p - 1)) := by
    rw [← Real.rpow_mul hcR]; congr 1; ring
  have h2 := hy2 (a := φ ^ ((2 * p + 1) / (3 * p)) * v ^ ((4 * p + 2) / 3)) (b := cR ^ (4 / 3 : ℝ))
    (by positivity) (Real.rpow_nonneg hcR _)
  rw [hconj, hs3, hs4] at h2
  have h3 : C₁ * (cR * φ ^ ((2 * p + 1) / (4 * p)) * v ^ (p + 1 / 2)) ^ (4 / 3 : ℝ) ≤
      ε * (φ * v ^ (2 * p)) + (C₁ * C₂) * cR ^ (4 * p / (p - 1)) := by
    rw [hs2]
    calc C₁ * ((φ ^ ((2 * p + 1) / (3 * p)) * v ^ ((4 * p + 2) / 3)) * cR ^ (4 / 3 : ℝ))
        ≤ C₁ * ((ε / C₁) * (φ * v ^ (2 * p)) + C₂ * cR ^ (4 * p / (p - 1))) :=
          mul_le_mul_of_nonneg_left h2 hC₁.le
      _ = ε * (φ * v ^ (2 * p)) + (C₁ * C₂) * cR ^ (4 * p / (p - 1)) := by
          field_simp [hC₁.ne']
  linarith

theorem pt_sq_term {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C > 0, ∀ {φ v g cR2 : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR2 →
      cR2 * φ ^ ((p + 1) / (2 * p)) * g ^ 2 ≤
        ε * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε * (φ * v ^ (2 * p)) + C * cR2 ^ (2 * p / (p - 1)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨C₂, hC₂, hy2⟩ := exists_young_rpow_eps hp hε
  refine ⟨C₂ / (4 * ε) ^ (p / (p - 1)),
    div_pos hC₂ (Real.rpow_pos_of_pos (by positivity) _), fun {φ v g cR2} hφ0 hv hg hcR2 ↦ ?_⟩
  rcases eq_or_lt_of_le hφ0 with rfl | hφp
  · rw [Real.zero_rpow (by positivity : (p + 1) / (2 * p) ≠ 0), mul_zero, zero_mul]
    positivity
  have heq : cR2 * φ ^ ((p + 1) / (2 * p)) * g ^ 2 =
      (φ ^ (1 / 2 : ℝ) * v ^ (-1 : ℝ) * g ^ 2) * (cR2 * φ ^ (1 / (2 * p)) * v) := by
    have hφe : φ ^ (1 / 2 : ℝ) * φ ^ (1 / (2 * p)) = φ ^ ((p + 1) / (2 * p)) := by
      rw [← Real.rpow_add hφp]; congr 1; field_simp [hp0]
    have hve : v ^ (-1 : ℝ) * v = 1 := by rw [Real.rpow_neg_one, inv_mul_cancel₀ hv.ne']
    calc cR2 * φ ^ ((p + 1) / (2 * p)) * g ^ 2
        = cR2 * (φ ^ (1 / 2 : ℝ) * φ ^ (1 / (2 * p))) * (v ^ (-1 : ℝ) * v) * g ^ 2 := by
          rw [hφe, hve, mul_one]
      _ = _ := by ring
  have h1 := young_two (a := φ ^ (1 / 2 : ℝ) * v ^ (-1 : ℝ) * g ^ 2)
    (b := cR2 * φ ^ (1 / (2 * p)) * v) hε
  rw [← heq] at h1
  have hs1 : (φ ^ (1 / 2 : ℝ) * v ^ (-1 : ℝ) * g ^ 2) ^ 2 = φ * v ^ (-2 : ℝ) * g ^ 4 := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (φ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hφ0,
      ← Real.rpow_natCast (v ^ (-1 : ℝ)) 2, ← Real.rpow_mul hv.le, ← pow_mul]
    norm_num
  have hs2 : (1 / (4 * ε)) * (cR2 * φ ^ (1 / (2 * p)) * v) ^ 2 =
      (φ ^ (1 / p) * v ^ 2) * (cR2 ^ 2 / (4 * ε)) := by
    have hφ2 : (φ ^ (1 / (2 * p))) ^ 2 = φ ^ (1 / p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hφ0]; congr 1; push_cast; field_simp [hp0]
    calc (1 / (4 * ε)) * (cR2 * φ ^ (1 / (2 * p)) * v) ^ 2
        = (1 / (4 * ε)) * (cR2 ^ 2 * (φ ^ (1 / (2 * p))) ^ 2 * v ^ 2) := by ring
      _ = (φ ^ (1 / p) * v ^ 2) * (cR2 ^ 2 / (4 * ε)) := by rw [hφ2]; ring
  have h2 := hy2 (a := φ ^ (1 / p) * v ^ 2) (b := cR2 ^ 2 / (4 * ε))
    (by positivity) (div_nonneg (sq_nonneg cR2) (by positivity))
  have hs3 : (φ ^ (1 / p) * v ^ 2) ^ p = φ * v ^ (2 * p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hφ0 _) (sq_nonneg v), ← Real.rpow_mul hφ0,
      one_div_mul_cancel hp0, Real.rpow_one, ← Real.rpow_natCast v 2, ← Real.rpow_mul hv.le]
    congr 1
  have hs4 : (cR2 ^ 2 / (4 * ε)) ^ (p / (p - 1)) =
      (1 / (4 * ε) ^ (p / (p - 1))) * cR2 ^ (2 * p / (p - 1)) := by
    rw [Real.div_rpow (sq_nonneg cR2) (by positivity), ← Real.rpow_natCast cR2 2,
      ← Real.rpow_mul hcR2]
    have e2 : ((2 : ℕ) : ℝ) * (p / (p - 1)) = 2 * p / (p - 1) := by push_cast; ring
    rw [e2]; ring
  rw [hs3, hs4] at h2
  rw [hs1, hs2] at h1
  have hrw : C₂ * (1 / (4 * ε) ^ (p / (p - 1)) * cR2 ^ (2 * p / (p - 1))) =
      C₂ / (4 * ε) ^ (p / (p - 1)) * cR2 ^ (2 * p / (p - 1)) := by ring
  linarith [h1, h2, hrw]

theorem pt_vt_grad {p εt ε : ℝ} (hp : 1 < p) (hεt : 0 < εt) (hε : 0 < ε) :
    ∃ C > 0, ∀ {φ v g vt cR : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ g → 0 ≤ cR →
      cR * φ ^ ((3 * p + 1) / (4 * p)) * |vt| * g ≤
        εt * (φ * vt ^ 2) + ε * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε * (φ * v ^ (2 * p)) +
          C * cR ^ (4 * p / (p - 1)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨C, hC, hsq⟩ := pt_sq_term hp hε
  refine ⟨C / (4 * εt) ^ (2 * p / (p - 1)),
    div_pos hC (Real.rpow_pos_of_pos (by positivity) _), fun {φ v g vt cR} hφ0 hv hg hcR ↦ ?_⟩
  rcases eq_or_lt_of_le hφ0 with rfl | hφp
  · rw [Real.zero_rpow (by positivity : (3 * p + 1) / (4 * p) ≠ 0), mul_zero, zero_mul, zero_mul]
    positivity
  have heq1 : cR * φ ^ ((3 * p + 1) / (4 * p)) * |vt| * g =
      (φ ^ (1 / 2 : ℝ) * |vt|) * (cR * φ ^ ((p + 1) / (4 * p)) * g) := by
    have hφe : φ ^ (1 / 2 : ℝ) * φ ^ ((p + 1) / (4 * p)) = φ ^ ((3 * p + 1) / (4 * p)) := by
      rw [← Real.rpow_add hφp]; congr 1; field_simp [hp0]; ring
    calc cR * φ ^ ((3 * p + 1) / (4 * p)) * |vt| * g
        = cR * (φ ^ (1 / 2 : ℝ) * φ ^ ((p + 1) / (4 * p))) * |vt| * g := by rw [hφe]
      _ = _ := by ring
  have h1 := young_two (a := φ ^ (1 / 2 : ℝ) * |vt|) (b := cR * φ ^ ((p + 1) / (4 * p)) * g) hεt
  rw [← heq1] at h1
  have hs1 : (φ ^ (1 / 2 : ℝ) * |vt|) ^ 2 = φ * vt ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (φ ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hφ0, sq_abs]
    norm_num
  have hs2 : (1 / (4 * εt)) * (cR * φ ^ ((p + 1) / (4 * p)) * g) ^ 2 =
      (cR ^ 2 / (4 * εt)) * φ ^ ((p + 1) / (2 * p)) * g ^ 2 := by
    have hφ2 : (φ ^ ((p + 1) / (4 * p))) ^ 2 = φ ^ ((p + 1) / (2 * p)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hφ0]; congr 1; push_cast; ring
    calc (1 / (4 * εt)) * (cR * φ ^ ((p + 1) / (4 * p)) * g) ^ 2
        = (cR ^ 2 / (4 * εt)) * (φ ^ ((p + 1) / (4 * p))) ^ 2 * g ^ 2 := by ring
      _ = _ := by rw [hφ2]
  have hs3 : (cR ^ 2 / (4 * εt)) ^ (2 * p / (p - 1)) =
      (1 / (4 * εt) ^ (2 * p / (p - 1))) * cR ^ (4 * p / (p - 1)) := by
    rw [Real.div_rpow (sq_nonneg cR) (by positivity), ← Real.rpow_natCast cR 2,
      ← Real.rpow_mul hcR]
    have e2 : ((2 : ℕ) : ℝ) * (2 * p / (p - 1)) = 4 * p / (p - 1) := by push_cast; ring
    rw [e2]; ring
  have hsq' := hsq hφ0 hv hg (cR2 := cR ^ 2 / (4 * εt)) (div_nonneg (sq_nonneg cR) (by positivity))
  rw [hs1, hs2] at h1; rw [hs3] at hsq'
  have hrw : C * (1 / (4 * εt) ^ (2 * p / (p - 1)) * cR ^ (4 * p / (p - 1))) =
      C / (4 * εt) ^ (2 * p / (p - 1)) * cR ^ (4 * p / (p - 1)) := by ring
  linarith [h1, hsq', hrw]

theorem pt_grad_fθ {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C1 C2 : ℝ, 0 < C1 ∧ 0 < C2 ∧
      ∀ {φ v g fθ cR : ℝ}, 0 ≤ φ → φ ≤ 1 → 0 < v → 0 ≤ g → 0 ≤ cR →
        cR * φ ^ ((3 * p + 1) / (4 * p)) * g * |fθ| ≤
          ε * (φ * v ^ (-2 : ℝ) * g ^ 4) + ε * (φ * v ^ (2 * p)) +
            C1 * (φ * fθ ^ 2) + C2 * cR ^ (4 * p / (p - 1)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have h3p1 : 0 < 3 * p - 1 := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  obtain ⟨C₁, hC₁, hy1⟩ := exists_young_rpow_eps (by norm_num : (1 : ℝ) < 4) hε
  obtain ⟨C₂, hC₂, hy2⟩ := exists_young_rpow_eps (by linarith : 1 < 3 * p) (div_pos hε hC₁)
  have hr3 : 1 < (3 * p - 1) / (2 * p) := (one_lt_div h2p_pos).mpr (by linarith)
  obtain ⟨C₃, hC₃, hy3⟩ := exists_young_rpow_eps hr3 one_pos
  refine ⟨C₁ * C₂, C₁ * C₂ * C₃, by positivity, by positivity,
    fun {φ v g fθ cR} hφ0 _ hv hg hcR ↦ ?_⟩
  rcases eq_or_lt_of_le hφ0 with rfl | hφp
  · rw [Real.zero_rpow (by positivity : (3 * p + 1) / (4 * p) ≠ 0), mul_zero, zero_mul, zero_mul]
    positivity
  have heq1 : cR * φ ^ ((3 * p + 1) / (4 * p)) * g * |fθ| =
      (φ ^ (1 / 4 : ℝ) * v ^ (-1 / 2 : ℝ) * g) *
        (cR * φ ^ ((2 * p + 1) / (4 * p)) * v ^ (1 / 2 : ℝ) * |fθ|) := by
    have hφe : φ ^ (1 / 4 : ℝ) * φ ^ ((2 * p + 1) / (4 * p)) = φ ^ ((3 * p + 1) / (4 * p)) := by
      rw [← Real.rpow_add hφp]; congr 1; field_simp [hp0]; ring
    have hve : v ^ (-1 / 2 : ℝ) * v ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hv, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.rpow_zero]
    calc cR * φ ^ ((3 * p + 1) / (4 * p)) * g * |fθ|
        = cR * (φ ^ (1 / 4 : ℝ) * φ ^ ((2 * p + 1) / (4 * p))) *
            (v ^ (-1 / 2 : ℝ) * v ^ (1 / 2 : ℝ)) * g * |fθ| := by rw [hφe, hve, mul_one]
      _ = _ := by ring
  have hs1 : (φ ^ (1 / 4 : ℝ) * v ^ (-1 / 2 : ℝ) * g) ^ (4 : ℝ) = φ * v ^ (-2 : ℝ) * g ^ 4 := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hφ0 _) (Real.rpow_nonneg hv.le _)) hg,
      Real.mul_rpow (Real.rpow_nonneg hφ0 _) (Real.rpow_nonneg hv.le _),
      ← Real.rpow_mul hφ0, ← Real.rpow_mul hv.le, ← Real.rpow_natCast g 4]
    norm_num
  have h1 := hy1 (a := φ ^ (1 / 4 : ℝ) * v ^ (-1 / 2 : ℝ) * g)
    (b := cR * φ ^ ((2 * p + 1) / (4 * p)) * v ^ (1 / 2 : ℝ) * |fθ|)
    (by positivity) (by positivity)
  rw [← heq1, hs1, show (4 : ℝ) / (4 - 1) = 4 / 3 by norm_num] at h1
  have heq2 : (cR * φ ^ ((2 * p + 1) / (4 * p)) * v ^ (1 / 2 : ℝ) * |fθ|) ^ (4 / 3 : ℝ) =
      (φ ^ (1 / (3 * p)) * v ^ (2 / 3 : ℝ)) *
        (cR ^ (4 / 3 : ℝ) * φ ^ (2 / 3 : ℝ) * |fθ| ^ (4 / 3 : ℝ)) := by
    have hφe : φ ^ (1 / (3 * p)) * φ ^ (2 / 3 : ℝ) =
        φ ^ ((2 * p + 1) / (4 * p) * (4 / 3)) := by
      rw [← Real.rpow_add hφp]; congr 1; field_simp [hp0]; ring
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg hcR (Real.rpow_nonneg hφ0 _))
        (Real.rpow_nonneg hv.le _)) (abs_nonneg _),
      Real.mul_rpow (mul_nonneg hcR (Real.rpow_nonneg hφ0 _)) (Real.rpow_nonneg hv.le _),
      Real.mul_rpow hcR (Real.rpow_nonneg hφ0 _), ← Real.rpow_mul hφ0, ← Real.rpow_mul hv.le,
      show (1 / 2 : ℝ) * (4 / 3) = 2 / 3 by norm_num, ← hφe]
    ring
  have hs2a : (φ ^ (1 / (3 * p)) * v ^ (2 / 3 : ℝ)) ^ (3 * p) = φ * v ^ (2 * p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hφ0 _) (Real.rpow_nonneg hv.le _),
      ← Real.rpow_mul hφ0, ← Real.rpow_mul hv.le,
      one_div_mul_cancel (by positivity : 3 * p ≠ 0), Real.rpow_one,
      show (2 / 3 : ℝ) * (3 * p) = 2 * p by ring]
  have hs2b : (cR ^ (4 / 3 : ℝ) * φ ^ (2 / 3 : ℝ) * |fθ| ^ (4 / 3 : ℝ)) ^
        (3 * p / (3 * p - 1)) =
      (φ ^ (2 * p / (3 * p - 1)) * |fθ| ^ (4 * p / (3 * p - 1))) * cR ^ (4 * p / (3 * p - 1)) := by
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hcR _) (Real.rpow_nonneg hφ0 _))
        (Real.rpow_nonneg (abs_nonneg _) _),
      Real.mul_rpow (Real.rpow_nonneg hcR _) (Real.rpow_nonneg hφ0 _),
      ← Real.rpow_mul hcR, ← Real.rpow_mul hφ0, ← Real.rpow_mul (abs_nonneg _)]
    have e1 : (4 / 3 : ℝ) * (3 * p / (3 * p - 1)) = 4 * p / (3 * p - 1) := by ring
    have e2 : (2 / 3 : ℝ) * (3 * p / (3 * p - 1)) = 2 * p / (3 * p - 1) := by ring
    rw [e1, e2]; ring
  have h2 := hy2 (a := φ ^ (1 / (3 * p)) * v ^ (2 / 3 : ℝ))
    (b := cR ^ (4 / 3 : ℝ) * φ ^ (2 / 3 : ℝ) * |fθ| ^ (4 / 3 : ℝ))
    (by positivity) (by positivity)
  rw [← heq2, hs2a, hs2b] at h2
  have h3 := hy3 (a := φ ^ (2 * p / (3 * p - 1)) * |fθ| ^ (4 * p / (3 * p - 1)))
    (b := cR ^ (4 * p / (3 * p - 1))) (by positivity) (by positivity)
  have hs3a : (φ ^ (2 * p / (3 * p - 1)) * |fθ| ^ (4 * p / (3 * p - 1))) ^ ((3 * p - 1) / (2 * p)) =
      φ * fθ ^ 2 := by
    have e1 : 2 * p / (3 * p - 1) * ((3 * p - 1) / (2 * p)) = 1 := by
      calc 2 * p / (3 * p - 1) * ((3 * p - 1) / (2 * p))
          = (2 * p / (2 * p)) * ((3 * p - 1) / (3 * p - 1)) := by ring
        _ = 1 := by rw [div_self h2p_pos.ne', div_self h3p1.ne', one_mul]
    have e2 : 4 * p / (3 * p - 1) * ((3 * p - 1) / (2 * p)) = ((2 : ℕ) : ℝ) := by
      calc 4 * p / (3 * p - 1) * ((3 * p - 1) / (2 * p))
          = 2 * ((2 * p / (2 * p)) * ((3 * p - 1) / (3 * p - 1))) := by ring
        _ = ((2 : ℕ) : ℝ) := by rw [div_self h2p_pos.ne', div_self h3p1.ne']; norm_num
    rw [Real.mul_rpow (Real.rpow_nonneg hφ0 _) (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul hφ0, ← Real.rpow_mul (abs_nonneg _), e1, Real.rpow_one,
      e2, Real.rpow_natCast, sq_abs]
  have hconj3 : ((3 * p - 1) / (2 * p)) / ((3 * p - 1) / (2 * p) - 1) = (3 * p - 1) / (p - 1) := by
    rw [show (3 * p - 1) / (2 * p) - 1 = (p - 1) / (2 * p) by field_simp [h2p_pos.ne']; ring]
    field_simp [hp1, h2p_pos.ne']
  have hs3b : (cR ^ (4 * p / (3 * p - 1))) ^ ((3 * p - 1) / (p - 1)) = cR ^ (4 * p / (p - 1)) := by
    rw [← Real.rpow_mul hcR]; congr 1
    calc 4 * p / (3 * p - 1) * ((3 * p - 1) / (p - 1))
        = (4 * p / (p - 1)) * ((3 * p - 1) / (3 * p - 1)) := by ring
      _ = 4 * p / (p - 1) := by rw [div_self h3p1.ne', mul_one]
  rw [one_mul, hs3a, hconj3, hs3b] at h3
  have h2' : (cR * φ ^ ((2 * p + 1) / (4 * p)) * v ^ (1 / 2 : ℝ) * |fθ|) ^ (4 / 3 : ℝ) ≤
      ε / C₁ * (φ * v ^ (2 * p)) + C₂ * (φ * fθ ^ 2 + C₃ * cR ^ (4 * p / (p - 1))) := by
    linarith [h2, mul_le_mul_of_nonneg_left h3 hC₂.le]
  have hcomb : C₁ * (cR * φ ^ ((2 * p + 1) / (4 * p)) * v ^ (1 / 2 : ℝ) * |fθ|) ^ (4 / 3 : ℝ) ≤
      ε * (φ * v ^ (2 * p)) + (C₁ * C₂) * (φ * fθ ^ 2) +
        (C₁ * C₂ * C₃) * cR ^ (4 * p / (p - 1)) := by
    calc C₁ * (cR * φ ^ ((2 * p + 1) / (4 * p)) * v ^ (1 / 2 : ℝ) * |fθ|) ^ (4 / 3 : ℝ)
        ≤ C₁ * (ε / C₁ * (φ * v ^ (2 * p)) +
            C₂ * (φ * fθ ^ 2 + C₃ * cR ^ (4 * p / (p - 1)))) :=
          mul_le_mul_of_nonneg_left h2' hC₁.le
      _ = ε * (φ * v ^ (2 * p)) + (C₁ * C₂) * (φ * fθ ^ 2) +
            (C₁ * C₂ * C₃) * cR ^ (4 * p / (p - 1)) := by
          field_simp [hC₁.ne']; ring
  linarith

theorem pt_M_gq1 {p v g M : ℝ} (hp : 1 < p) (hv : 0 < v) (hg : 0 ≤ g) (hM : 0 ≤ M)
    (hM1 : M ≤ 1) :
    M * g ^ (2 * p / (p + 1) + 1) ≤ v ^ (-1 : ℝ) * g ^ 3 + v ^ p * g := by
  let q : ℝ := 2 * p / (p + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq2 : q < 2 := by dsimp [q]; rw [div_lt_iff₀ (by linarith)]; linarith
  have h2q : 0 < 2 - q := sub_pos.mpr hq2
  have hr : 1 < 2 / q := (one_lt_div hq).mpr hq2
  have hc_pair : Real.HolderConjugate (2 / q) (2 / (2 - q)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨hr, ?_⟩
    field_simp [hq.ne', h2q.ne']
    ring
  have h1 := Real.young_inequality_of_nonneg
    (by positivity : 0 ≤ v ^ (-(q / 2)) * g ^ q) (by positivity : 0 ≤ M * v ^ (q / 2)) hc_pair
  have hprod : (v ^ (-(q / 2)) * g ^ q) * (M * v ^ (q / 2)) = M * g ^ q := by
    calc (v ^ (-(q / 2)) * g ^ q) * (M * v ^ (q / 2))
        = M * (v ^ (-(q / 2)) * v ^ (q / 2)) * g ^ q := by ring
      _ = M * g ^ q := by rw [← Real.rpow_add hv, neg_add_cancel, Real.rpow_zero, mul_one]
  have hp1 : (v ^ (-(q / 2)) * g ^ q) ^ (2 / q) / (2 / q) ≤ v ^ (-1 : ℝ) * g ^ 2 := by
    rw [Real.mul_rpow (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg hg _),
      ← Real.rpow_mul hv.le, ← Real.rpow_mul hg, show -(q / 2) * (2 / q) = -1 by
        field_simp [hq.ne'],
      show q * (2 / q) = ((2 : ℕ) : ℝ) by field_simp [hq.ne']; norm_num, Real.rpow_natCast]
    exact div_le_self (by positivity) hr.le
  have hp2 : (M * v ^ (q / 2)) ^ (2 / (2 - q)) / (2 / (2 - q)) ≤ v ^ p := by
    have h2qm : 2 / (2 - q) = p + 1 := by
      dsimp [q]; field_simp [(by linarith : p + 1 ≠ 0)]; ring
    have hq2p : q / 2 * (p + 1) = p := by dsimp [q]; field_simp [(by linarith : p + 1 ≠ 0)]
    rw [Real.mul_rpow hM (Real.rpow_nonneg hv.le _), ← Real.rpow_mul hv.le, h2qm, hq2p]
    have hdiv : (1 : ℝ) ≤ p + 1 := by linarith
    refine (div_le_self (by positivity) hdiv).trans ?_
    calc M ^ (p + 1) * v ^ p ≤ 1 * v ^ p := by
          gcongr; exact Real.rpow_le_one hM hM1 (by positivity)
      _ = v ^ p := one_mul _
  have hMgq : M * g ^ q ≤ v ^ (-1 : ℝ) * g ^ 2 + v ^ p := by linarith [h1, hprod, hp1, hp2]
  have hgp : g ^ (q + 1) = g ^ q * g := by
    rw [Real.rpow_add' hg (by positivity), Real.rpow_one]
  rw [hgp, show M * (g ^ q * g) = (M * g ^ q) * g by ring]
  calc (M * g ^ q) * g ≤ (v ^ (-1 : ℝ) * g ^ 2 + v ^ p) * g := mul_le_mul_of_nonneg_right hMgq hg
    _ = v ^ (-1 : ℝ) * g ^ 3 + v ^ p * g := by ring

theorem pt_dt_phi_vp1 {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ C > 0, ∀ {φ v cR2 : ℝ}, 0 ≤ φ → 0 < v → 0 ≤ cR2 →
      cR2 * φ ^ ((p + 1) / (2 * p)) * v ^ (p + 1) ≤
        ε * (φ * v ^ (2 * p)) + C * cR2 ^ (2 * p / (p - 1)) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  have hp1m : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hr : 1 < (2 * p) / (p + 1) := (one_lt_div (by linarith)).mpr (by linarith)
  obtain ⟨C, hC, hy⟩ := exists_young_rpow_eps hr hε
  refine ⟨C, hC, fun {φ v cR2} hφ0 hv hcR2 ↦ ?_⟩
  have hsub : 2 * p / (p + 1) - 1 = (p - 1) / (p + 1) := by field_simp [hp1]; ring
  have hconj : (2 * p / (p + 1)) / (2 * p / (p + 1) - 1) = 2 * p / (p - 1) := by
    rw [hsub]; field_simp [hp1, hp1m]
  have hs1 : (φ ^ ((p + 1) / (2 * p)) * v ^ (p + 1)) ^ (2 * p / (p + 1)) = φ * v ^ (2 * p) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hφ0 _) (Real.rpow_nonneg hv.le _),
      ← Real.rpow_mul hφ0, ← Real.rpow_mul hv.le,
      show (p + 1) / (2 * p) * (2 * p / (p + 1)) = 1 by
        field_simp [(by positivity : 2 * p ≠ 0), hp1],
      Real.rpow_one, show (p + 1) * (2 * p / (p + 1)) = 2 * p by field_simp [hp1]]
  have h1 := hy (a := φ ^ ((p + 1) / (2 * p)) * v ^ (p + 1)) (b := cR2)
    (by positivity) hcR2
  rw [hs1, hconj] at h1
  linarith [h1]

end PointwiseYoungBounds

section VtIntegralBound

/-- Integral estimate `\eqref{int-phi-t}` (`main.tex:1018-1040`) for `∬ φ v_t²` with explicit
constant `C_I = 2 * (1 / (p + 1) + 4)` on the `ε`-weighted `I` and `L` terms. -/
theorem bound_vt_integral {N : ℕ} {p C_φ ε : ℝ} (hp : 1 < p) (hC_φ : 0 < C_φ) (hε : 0 < ε) :
    ∃ C_M C_R C_f : ℝ, 0 < C_M ∧ 0 < C_R ∧ 0 < C_f ∧
      ∀ {M R θ : ℝ}, 0 ≤ M → M ≤ 1 → 0 < R → 0 < θ →
        ∀ {u φ : EuclideanSpace ℝ (Fin N) → ℝ → ℝ},
          IsClassicalSemilinearGradientSolOn p (2 * p / (p + 1)) M (Metric.ball 0 R)
            (Set.Ioo (-(R ^ 2)) (R ^ 2)) u →
          ContDiff ℝ 2 (Function.uncurry φ) →
          HasCompactSupport (Function.uncurry φ) →
          tsupport (Function.uncurry φ) ⊆ Metric.ball 0 R ×ˢ Set.Ioo (-(R ^ 2)) (R ^ 2) →
          (∀ x t, 0 ≤ φ x t ∧ φ x t ≤ 1) →
          (∀ x t, φ x t = 0 →
            gradient (fun y ↦ φ y t) x = 0 ∧ Δ (fun y ↦ φ y t) x = 0 ∧ deriv (φ x) t = 0) →
          (∀ x t, ‖gradient (fun y ↦ φ y t) x‖ ≤ C_φ * R⁻¹ * φ x t ^ ((3 * p + 1) / (4 * p))) →
          (∀ x t, |deriv (φ x) t| ≤ C_φ * R ^ (-2 : ℝ) * φ x t ^ ((p + 1) / (2 * p))) →
          let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
          let I₀ := Set.Ioo (-(R ^ 2)) (R ^ 2)
          let v := fun x t ↦ u x t + θ
          let f_θ := fun x t ↦ u x t ^ p - v x t ^ p
          let C_I : ℝ := 2 * (1 / (p + 1) + 4)
          (∫ t in I₀, ∫ x in Ω, φ x t * deriv (v x) t ^ 2) ≤
            ε * C_I * (∫ t in I₀, ∫ x in Ω,
                φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
              ε * C_I * (∫ t in I₀, ∫ x in Ω, φ x t * v x t ^ (2 * p)) +
              C_M * M ^ (2 * (p + 1) / p) * (∫ t in I₀, ∫ x in Ω,
                φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
              C_R * (volume I₀).toReal * (volume Ω).toReal * R ^ (-(4 * p) / (p - 1)) +
              C_f * (∫ t in I₀, ∫ x in Ω, φ x t * f_θ x t ^ 2) := by
  obtain ⟨Cd1, hCd1, hpt_dt⟩ := pt_dt_phi_vp1 hp hε
  obtain ⟨Cm1, hCm1, hpt_M⟩ := pt_M2_g2q hp hε
  obtain ⟨Cv1, hCv1, hpt_vg⟩ := pt_vt_grad hp (by norm_num : (0 : ℝ) < 1 / 8) hε
  obtain ⟨Cs1, hCs1, hpt_sq⟩ := pt_sq_term hp hε
  let C_I : ℝ := 2 * (1 / (p + 1) + 4)
  let C_M : ℝ := 4 * Cm1
  let C_R : ℝ := 2 * ((1 / (p + 1)) * Cd1 * C_φ ^ (2 * p / (p - 1)) +
    Cv1 * C_φ ^ (4 * p / (p - 1)) + Cs1 * ((1 / 2 : ℝ) * C_φ) ^ (2 * p / (p - 1)))
  let C_f : ℝ := 4
  refine ⟨C_M, C_R, C_f, by positivity, by positivity, by positivity,
    fun {M R θ} hM _ hR hθ u φ hu hφ_cd hφ_cpt hφ_supp hφ_rng _ hφ_grad hφ_dt ↦ ?_⟩
  let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin N)) R
  let I₀ := Set.Ioo (-(R ^ 2)) (R ^ 2)
  have hΩ_lt : volume Ω < ⊤ := Metric.isBounded_ball.measure_lt_top
  have hI₀_lt : volume I₀ < ⊤ := (Metric.isBounded_Ioo _ _).measure_lt_top
  let q : ℝ := 2 * p / (p + 1)
  have hq : 0 < q := by dsimp [q]; positivity
  rcases isClassicalSemilinearGradientSolOn_iff.mp hu with ⟨hu_c21, hu_nn, hu_pde⟩
  have hv_c21 := isClassicalC21On_add_const hu_c21 θ
  rcases isClassicalC21On_def.mp hv_c21 with ⟨_, _, _, hv_t_cd, _, hv_grad, hv_f2, hv_dt⟩
  let v := fun x t ↦ u x t + θ
  let f_θ := fun x t ↦ u x t ^ p - v x t ^ p
  have hv_pos : ∀ x ∈ Ω, ∀ t ∈ I₀, 0 < v x t := fun x hx t ht ↦
    add_pos_of_nonneg_of_pos (hu_nn x hx t ht) hθ
  have hv_lap : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      Δ (fun y ↦ v y z.2) z.1) (Ω ×ˢ I₀) :=
    ((TauCeti.traceL (E := EuclideanSpace ℝ (Fin N)) (F := ℝ)).continuous.continuousOn.comp
      hv_f2 fun _ _ ↦ Set.mem_univ _).congr fun z _ ↦ by
        dsimp only [Function.comp_apply, v]; rw [← TauCeti.laplacian_eq_traceL]
  have hvc_u := isClassicalC21On_def.mp hu_c21
  have hv_cont : ContinuousOn (Function.uncurry v) (Ω ×ˢ I₀) :=
    hvc_u.2.2.2.2.1.add continuousOn_const
  have hv_rpow (r : ℝ) : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ v z.1 z.2 ^ r)
      (Ω ×ˢ I₀) := hv_cont.rpow_const fun z hz ↦ Or.inl (hv_pos z.1 hz.1 z.2 hz.2).ne'
  have hg_rpow {r : ℝ} (hr : 0 < r) : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      ‖gradient (fun y ↦ v y z.2) z.1‖ ^ r) (Ω ×ˢ I₀) :=
    hv_grad.norm.rpow_const fun _ _ ↦ Or.inr hr.le
  have hfθ_cont : ContinuousOn (Function.uncurry f_θ) (Ω ×ˢ I₀) :=
    (hvc_u.2.2.2.2.1.rpow_const fun _ _ ↦ Or.inr (zero_lt_one.trans hp).le).fun_sub (hv_rpow p)
  have hφ_c0 : ContinuousOn (Function.uncurry φ) (Ω ×ˢ I₀) := hφ_cd.continuous.continuousOn
  have hφdt_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦ deriv (φ z.1) z.2)
      (Ω ×ˢ I₀) := (continuous_deriv_φ (hφ_cd.of_le (by norm_num))).continuousOn
  have hφg_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
      gradient (fun y ↦ φ y z.2) z.1) (Ω ×ˢ I₀) :=
    (continuous_gradient_φ (hφ_cd.of_le (by norm_num))).continuousOn
  have mkP (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I₀))
      (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :=
    setIntegral_time_space_eq_prod Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp hF hF0
  have mkI (F : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (hF : ContinuousOn (Function.uncurry F) (Ω ×ˢ I₀))
      (hF0 : ∀ x t, (x, t) ∉ tsupport (Function.uncurry φ) → F x t = 0) :
      Integrable (Function.uncurry F) volume :=
    integrable_of_φ Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp hF hF0
  have hpde : ∀ x ∈ Ω, ∀ t ∈ I₀, deriv (v x) t =
      v x t ^ p + M * ‖gradient (fun y ↦ v y t) x‖ ^ q + Δ (fun y ↦ v y t) x + f_θ x t := by
    intro x hx t ht
    have heq := hu_pde x hx t ht
    rw [← deriv_add_const θ, ← gradient_add_const (fun y ↦ u y t) θ x,
      ← laplacian_add_const (fun y ↦ u y t) θ x] at heq
    dsimp only [v, f_θ]; linarith
  let fVt := fun x t ↦ φ x t * deriv (v x) t ^ 2
  let fI := fun x t ↦ φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4
  let fL := fun x t ↦ φ x t * v x t ^ (2 * p)
  let fF2 := fun x t ↦ φ x t * f_θ x t ^ 2
  let Vt := ∫ t in I₀, ∫ x in Ω, fVt x t
  let I := ∫ t in I₀, ∫ x in Ω, fI x t
  let L := ∫ t in I₀, ∫ x in Ω, fL x t
  let F2 := ∫ t in I₀, ∫ x in Ω, fF2 x t
  have cVt : ContinuousOn (Function.uncurry fVt) (Ω ×ˢ I₀) := hφ_c0.fun_mul (hv_dt.fun_pow 2)
  have zVt (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fVt x t = 0 := by
    simp [fVt, φ_eq_zero_of_notMem x t h]
  have cI : ContinuousOn (Function.uncurry fI) (Ω ×ˢ I₀) :=
    (hφ_c0.fun_mul (hv_rpow (-2))).fun_mul (hv_grad.norm.fun_pow 4)
  have zI (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fI x t = 0 := by
    simp [fI, φ_eq_zero_of_notMem x t h]
  have cL : ContinuousOn (Function.uncurry fL) (Ω ×ˢ I₀) := hφ_c0.fun_mul (hv_rpow (2 * p))
  have zL (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fL x t = 0 := by
    simp [fL, φ_eq_zero_of_notMem x t h]
  have cF2 : ContinuousOn (Function.uncurry fF2) (Ω ×ˢ I₀) := hφ_c0.fun_mul (hfθ_cont.fun_pow 2)
  have zF2 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : fF2 x t = 0 := by
    simp [fF2, φ_eq_zero_of_notMem x t h]
  have hI_nn : 0 ≤ I := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    setIntegral_nonneg measurableSet_ball fun x hx ↦ by
      have hvx := (hv_pos x hx t ht).le
      exact mul_nonneg (mul_nonneg (hφ_rng x t).1 (Real.rpow_nonneg hvx _))
        (pow_nonneg (norm_nonneg _) 4)
  have hL_nn : 0 ≤ L := setIntegral_nonneg measurableSet_Ioo fun t ht ↦
    setIntegral_nonneg measurableSet_ball fun x hx ↦
      mul_nonneg (hφ_rng x t).1 (Real.rpow_nonneg (hv_pos x hx t ht).le _)
  let A1 := fun x t ↦ φ x t * deriv (v x) t * v x t ^ p
  let A2 := fun x t ↦ M * φ x t * deriv (v x) t * ‖gradient (fun y ↦ v y t) x‖ ^ q
  let A3 := fun x t ↦ φ x t * deriv (v x) t * Δ (fun y ↦ v y t) x
  let A4 := fun x t ↦ φ x t * deriv (v x) t * f_θ x t
  have cA1 : ContinuousOn (Function.uncurry A1) (Ω ×ˢ I₀) :=
    (hφ_c0.fun_mul hv_dt).fun_mul (hv_rpow p)
  have zA1 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : A1 x t = 0 := by
    simp [A1, φ_eq_zero_of_notMem x t h]
  have cA2 : ContinuousOn (Function.uncurry A2) (Ω ×ˢ I₀) :=
    ((continuousOn_const.fun_mul hφ_c0).fun_mul hv_dt).fun_mul (hg_rpow hq)
  have zA2 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : A2 x t = 0 := by
    simp [A2, φ_eq_zero_of_notMem x t h]
  have cA3 : ContinuousOn (Function.uncurry A3) (Ω ×ˢ I₀) := (hφ_c0.fun_mul hv_dt).fun_mul hv_lap
  have zA3 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : A3 x t = 0 := by
    simp [A3, φ_eq_zero_of_notMem x t h]
  have cA4 : ContinuousOn (Function.uncurry A4) (Ω ×ˢ I₀) :=
    (hφ_c0.fun_mul hv_dt).fun_mul hfθ_cont
  have zA4 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : A4 x t = 0 := by
    simp [A4, φ_eq_zero_of_notMem x t h]
  have hVt_split : Vt = (∫ t in I₀, ∫ x in Ω, A1 x t) + (∫ t in I₀, ∫ x in Ω, A2 x t) +
      (∫ t in I₀, ∫ x in Ω, A3 x t) + ∫ t in I₀, ∫ x in Ω, A4 x t := by
    rw [show Vt = ∫ z, Function.uncurry fVt z from mkP fVt cVt zVt,
      mkP A1 cA1 zA1, mkP A2 cA2 zA2, mkP A3 cA3 zA3, mkP A4 cA4 zA4]
    have i1 := mkI A1 cA1 zA1; have i2 := mkI A2 cA2 zA2
    have i3 := mkI A3 cA3 zA3; have i4 := mkI A4 cA4 zA4
    have i12 : Integrable (fun z ↦ Function.uncurry A1 z + Function.uncurry A2 z) volume :=
      i1.add i2
    have i123 : Integrable
        (fun z ↦ Function.uncurry A1 z + Function.uncurry A2 z + Function.uncurry A3 z) volume :=
      i12.add i3
    have hsum : ∫ z, Function.uncurry fVt z =
        ∫ z, Function.uncurry A1 z + Function.uncurry A2 z +
          Function.uncurry A3 z + Function.uncurry A4 z := by
      refine integral_congr_ae (.of_forall fun ⟨x, t⟩ ↦ ?_)
      by_cases h : (x, t) ∈ Ω ×ˢ I₀
      · dsimp [fVt, A1, A2, A3, A4]; rw [hpde x h.1 t h.2]; ring
      · have hk : (x, t) ∉ tsupport (Function.uncurry φ) := fun hk ↦ h (hφ_supp hk)
        simp [zVt x t hk, zA1 x t hk, zA2 x t hk, zA3 x t hk, zA4 x t hk]
    rw [hsum, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
  have hR2_eq : (R ^ (-2 : ℝ)) ^ (2 * p / (p - 1)) = R ^ (-(4 * p) / (p - 1)) := by
    rw [← Real.rpow_mul hR.le]; congr 1; ring
  have hR1_eq : (R⁻¹) ^ (4 * p / (p - 1)) = R ^ (-(4 * p) / (p - 1)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_mul hR.le]; congr 1; ring
  have hB1 : (∫ t in I₀, ∫ x in Ω, A1 x t) ≤
      (1 / (p + 1)) * ε * L +
        ((1 / (p + 1)) * Cd1 * C_φ ^ (2 * p / (p - 1))) * (volume I₀).toReal *
          (volume Ω).toReal * R ^ (-(4 * p) / (p - 1)) := by
    have hibp_t : ∫ t in I₀, ∫ x in Ω, φ x t * deriv (v x) t * v x t ^ p =
        -(1 / (p + 1)) * ∫ t in I₀, ∫ x in Ω, deriv (φ x) t * v x t ^ (p + 1) := by
      have hp1 : p + 1 ≠ 0 := by linarith
      have hw_diff : ∀ x ∈ Ω, ContDiffOn ℝ 1 (fun t ↦ v x t ^ (p + 1)) I₀ := fun x hx t ht ↦
        ((Real.contDiffAt_rpow_const_of_ne (hv_pos x hx t ht).ne').comp t
          ((hv_t_cd x hx).contDiffAt (isOpen_Ioo.mem_nhds ht))).contDiffWithinAt
      have hw_dt_eq : ∀ x ∈ Ω, ∀ t ∈ I₀,
          deriv (fun s ↦ v x s ^ (p + 1)) t = (p + 1) * v x t ^ p * deriv (v x) t :=
        fun x hx t ht ↦ by
          have hd := (Real.hasDerivAt_rpow_const (p := p + 1)
            (Or.inl (hv_pos x hx t ht).ne')).comp t
            (((hv_t_cd x hx).differentiableOn one_ne_zero t ht).differentiableAt
              (isOpen_Ioo.mem_nhds ht)).hasDerivAt
          change HasDerivAt (fun s ↦ v x s ^ (p + 1))
            ((p + 1) * v x t ^ (p + 1 - 1) * deriv (v x) t) t at hd
          simpa [add_sub_cancel_right, mul_assoc] using hd.deriv
      have hw_dt_c0 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin N) × ℝ ↦
          deriv (fun s ↦ v z.1 s ^ (p + 1)) z.2) (Ω ×ˢ I₀) :=
        ((continuousOn_const (c := p + 1).fun_mul (hv_rpow p)).fun_mul hv_dt).congr fun z hz ↦
          hw_dt_eq z.1 hz.1 z.2 hz.2
      have hibp := setIntegral_time_ibp Metric.isOpen_ball isOpen_Ioo (hφ_cd.of_le (by norm_num))
        hφ_cpt hφ_supp hw_diff (hv_rpow (p + 1)) hw_dt_c0
      have hl : (∫ t in I₀, ∫ x in Ω, φ x t * deriv (v x) t * v x t ^ p) =
          (1 / (p + 1)) * ∫ t in I₀, ∫ x in Ω, φ x t * deriv (fun s ↦ v x s ^ (p + 1)) t := by
        rw [mkP (fun x t ↦ φ x t * deriv (v x) t * v x t ^ p)
            ((hφ_c0.fun_mul hv_dt).fun_mul (hv_rpow p))
            fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h],
          mkP (fun x t ↦ φ x t * deriv (fun s ↦ v x s ^ (p + 1)) t) (hφ_c0.fun_mul hw_dt_c0)
            fun x t h ↦ by simp [φ_eq_zero_of_notMem x t h], ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ⟨x, t⟩ ↦ ?_)
        by_cases h : (x, t) ∈ Ω ×ˢ I₀
        · simp only [Function.uncurry_apply_pair, hw_dt_eq x h.1 t h.2]; field_simp [hp1]
        · simp [φ_eq_zero_of_notMem x t fun hk ↦ h (hφ_supp hk)]
      rw [hl, hibp]; ring
    have h1 : (∫ t in I₀, ∫ x in Ω, A1 x t) ≤
        (1 / (p + 1)) * ∫ t in I₀, ∫ x in Ω, |deriv (φ x) t| * v x t ^ (p + 1) := by
      change ∫ t in I₀, ∫ x in Ω, φ x t * deriv (v x) t * v x t ^ p ≤ _
      rw [hibp_t]
      have hl : -(1 / (p + 1)) * ∫ t in I₀, ∫ x in Ω, deriv (φ x) t * v x t ^ (p + 1) ≤
          (1 / (p + 1)) * |∫ t in I₀, ∫ x in Ω, deriv (φ x) t * v x t ^ (p + 1)| := by
        have := neg_le_abs (∫ t in I₀, ∫ x in Ω, deriv (φ x) t * v x t ^ (p + 1))
        nlinarith [show (0 : ℝ) < 1 / (p + 1) by positivity]
      refine hl.trans (mul_le_mul_of_nonneg_left (abs_setIntegral_time_space_le Metric.isOpen_ball
        isOpen_Ioo hφ_cpt hφ_supp (hφdt_c0.fun_mul (hv_rpow (p + 1)))
        (hφdt_c0.abs.fun_mul (hv_rpow (p + 1)))
        (fun x t h ↦ by simp [deriv_φ_eq_zero_of_notMem x t h])
        (fun x t h ↦ by simp [deriv_φ_eq_zero_of_notMem x t h])
        fun x hx t ht ↦ by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hv_pos x hx t ht).le _)]) (by positivity))
    have h2 : ∫ t in I₀, ∫ x in Ω, |deriv (φ x) t| * v x t ^ (p + 1) ≤
        ε * L + (Cd1 * (C_φ * R ^ (-2 : ℝ)) ^ (2 * p / (p - 1))) *
          ((volume I₀).toReal * (volume Ω).toReal) := by
      have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
        hφ_cpt hφ_supp (F := fun x t ↦ |deriv (φ x) t| * v x t ^ (p + 1))
        (G := fun x t ↦ ε * fL x t) (Cd1 * (C_φ * R ^ (-2 : ℝ)) ^ (2 * p / (p - 1)))
        (hφdt_c0.abs.fun_mul (hv_rpow (p + 1))) (continuousOn_const.fun_mul cL)
        (fun x t h ↦ by simp [deriv_φ_eq_zero_of_notMem x t h]) (fun x t h ↦ by simp [zL x t h])
        fun x hx t ht ↦ (mul_le_mul_of_nonneg_right (hφ_dt x t)
          (Real.rpow_nonneg (hv_pos x hx t ht).le _)).trans
            (hpt_dt (hφ_rng x t).1 (hv_pos x hx t ht) (by positivity : 0 ≤ C_φ * R ^ (-2 : ℝ)))
      have hrhs : ∫ z, Function.uncurry (fun x t ↦ ε * fL x t) z = ε * L := by
        change ∫ z, ε * Function.uncurry fL z = _
        rw [integral_const_mul, ← mkP fL cL zL]
      rw [mkP (fun x t ↦ ε * fL x t) (continuousOn_const.fun_mul cL)
          (fun x t h ↦ by simp [zL x t h]), hrhs] at hm
      linarith [hm]
    have hpow : (C_φ * R ^ (-2 : ℝ)) ^ (2 * p / (p - 1)) =
        C_φ ^ (2 * p / (p - 1)) * R ^ (-(4 * p) / (p - 1)) := by
      rw [Real.mul_rpow hC_φ.le (Real.rpow_nonneg hR.le _), hR2_eq]
    rw [hpow] at h2
    calc (∫ t in I₀, ∫ x in Ω, A1 x t)
        ≤ (1 / (p + 1)) * (ε * L + Cd1 * (C_φ ^ (2 * p / (p - 1)) * R ^ (-(4 * p) / (p - 1))) *
            ((volume I₀).toReal * (volume Ω).toReal)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = _ := by ring
  have hB2 : (∫ t in I₀, ∫ x in Ω, A2 x t) ≤
      (1 / 8 : ℝ) * Vt + 2 * ε * L + 2 * Cm1 * M ^ (2 * (p + 1) / p) * I := by
    let G := fun x t ↦ (1 / 8 : ℝ) * fVt x t + 2 * ε * fL x t +
      2 * Cm1 * M ^ (2 * (p + 1) / p) * fI x t
    have cG : ContinuousOn (Function.uncurry G) (Ω ×ˢ I₀) :=
      ((continuousOn_const.fun_mul cVt).fun_add (continuousOn_const.fun_mul cL)).fun_add
        (continuousOn_const.fun_mul cI)
    have zG (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G x t = 0 := by
      simp [G, zVt x t h, zL x t h, zI x t h]
    have hm := setIntegral_time_space_mono Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp cA2 cG zA2
      zG fun x hx t ht ↦ by
        have h1 := young_two (a := deriv (v x) t) (b := M * ‖gradient (fun y ↦ v y t) x‖ ^ q)
          (by norm_num : (0 : ℝ) < 1 / 8)
        have hsq : (M * ‖gradient (fun y ↦ v y t) x‖ ^ q) ^ 2 =
            M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q) := by
          rw [mul_pow, ← Real.rpow_natCast (‖gradient (fun y ↦ v y t) x‖ ^ q) 2,
            ← Real.rpow_mul (norm_nonneg (gradient (fun y ↦ v y t) x)), Nat.cast_ofNat,
            mul_comm q 2]
        have h2 := mul_le_mul_of_nonneg_left h1 (hφ_rng x t).1
        rw [hsq] at h2
        have h3 := hpt_M (v := v x t) (g := ‖gradient (fun y ↦ v y t) x‖) (M := M)
          (hv_pos x hx t ht) (norm_nonneg (gradient (fun y ↦ v y t) x)) hM
        have h3' : φ x t * (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * q)) ≤
            φ x t * (ε * v x t ^ (2 * p) +
              Cm1 * M ^ (2 * (p + 1) / p) * (v x t ^ (-2 : ℝ) *
                ‖gradient (fun y ↦ v y t) x‖ ^ 4)) := by
          change φ x t * (M ^ 2 * ‖gradient (fun y ↦ v y t) x‖ ^ (2 * (2 * p / (p + 1)))) ≤ _
          exact mul_le_mul_of_nonneg_left h3 (hφ_rng x t).1
        have hc1 : 1 / (4 * (1 / 8 : ℝ)) = 2 := by norm_num
        rw [hc1] at h2
        have hstep := mul_le_mul_of_nonneg_left h3' (by norm_num : (0 : ℝ) ≤ 2)
        have hA2 : A2 x t = φ x t * (deriv (v x) t * (M * ‖gradient (fun y ↦ v y t) x‖ ^ q)) := by
          dsimp only [A2]; ring
        have hG : G x t = 1 / 8 * (φ x t * deriv (v x) t ^ 2) +
            2 * (φ x t * (ε * v x t ^ (2 * p) +
              Cm1 * M ^ (2 * (p + 1) / p) * (v x t ^ (-2 : ℝ) *
                ‖gradient (fun y ↦ v y t) x‖ ^ 4))) := by
          dsimp only [G, fVt, fL, fI]; ring
        linarith [hA2, h2, hstep, hG]
    rw [mkP G cG zG] at hm
    have iVt := mkI fVt cVt zVt; have iL := mkI fL cL zL; have iI := mkI fI cI zI
    have i12 : Integrable (fun z ↦ (1 / 8 : ℝ) * Function.uncurry fVt z +
        2 * ε * Function.uncurry fL z) volume := (iVt.const_mul _).add (iL.const_mul _)
    have hG_eq : ∫ z, Function.uncurry G z =
        ∫ z, ((1 / 8 : ℝ) * Function.uncurry fVt z + 2 * ε * Function.uncurry fL z) +
          2 * Cm1 * M ^ (2 * (p + 1) / p) * Function.uncurry fI z := rfl
    rw [hG_eq, integral_add i12 (iI.const_mul _), integral_add (iVt.const_mul _) (iL.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← mkP fVt cVt zVt, ← mkP fL cL zL, ← mkP fI cI zI] at hm
    linarith [hm]
  have hB3 : (∫ t in I₀, ∫ x in Ω, A3 x t) ≤
      (1 / 8 : ℝ) * Vt + 2 * ε * I + 2 * ε * L +
        (Cv1 * C_φ ^ (4 * p / (p - 1)) + Cs1 * ((1 / 2 : ℝ) * C_φ) ^ (2 * p / (p - 1))) *
          (volume I₀).toReal * (volume Ω).toReal * R ^ (-(4 * p) / (p - 1)) := by
    have hibp_x := setIntegral_mixed_time_space_ibp Metric.isOpen_ball isOpen_Ioo hφ_cd hφ_cpt
      hφ_supp hv_c21
    have hsplit : (∫ t in I₀, ∫ x in Ω, A3 x t) =
        -(∫ t in I₀, ∫ x in Ω,
            deriv (v x) t * ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ v y t) x⟫_ℝ) +
          (1 / 2 : ℝ) *
            ∫ t in I₀, ∫ x in Ω, deriv (φ x) t * ‖gradient (fun y ↦ v y t) x‖ ^ 2 := hibp_x
    have h3a : -(∫ t in I₀, ∫ x in Ω,
          deriv (v x) t * ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ v y t) x⟫_ℝ) ≤
        (1 / 8 : ℝ) * Vt + ε * I + ε * L +
          (Cv1 * C_φ ^ (4 * p / (p - 1))) * (volume I₀).toReal * (volume Ω).toReal *
            R ^ (-(4 * p) / (p - 1)) := by
      let F3a := fun x t ↦
        -(deriv (v x) t * ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ v y t) x⟫_ℝ)
      let G3a := fun x t ↦ (1 / 8 : ℝ) * fVt x t + ε * fI x t + ε * fL x t
      have cF3a : ContinuousOn (Function.uncurry F3a) (Ω ×ˢ I₀) :=
        (hv_dt.fun_mul (hφg_c0.inner hv_grad)).fun_neg
      have zF3a (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : F3a x t = 0 := by
        simp [F3a, gradient_φ_eq_zero_of_notMem x t h]
      have cG3a : ContinuousOn (Function.uncurry G3a) (Ω ×ˢ I₀) :=
        ((continuousOn_const.fun_mul cVt).fun_add (continuousOn_const.fun_mul cI)).fun_add
          (continuousOn_const.fun_mul cL)
      have zG3a (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G3a x t = 0 := by
        simp [G3a, zVt x t h, zI x t h, zL x t h]
      have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
        hφ_cpt hφ_supp (Cv1 * (C_φ * R⁻¹) ^ (4 * p / (p - 1))) cF3a cG3a zF3a zG3a
        fun x hx t ht ↦ by
          have hin : F3a x t ≤ ‖gradient (fun y ↦ φ y t) x‖ * |deriv (v x) t| *
              ‖gradient (fun y ↦ v y t) x‖ := by
            have ha := (neg_le_abs _).trans (abs_mul (deriv (v x) t)
              ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ v y t) x⟫_ℝ).le
            have hb := mul_le_mul_of_nonneg_left
              (abs_real_inner_le_norm (gradient (fun y ↦ φ y t) x) (gradient (fun y ↦ v y t) x))
              (abs_nonneg (deriv (v x) t))
            calc F3a x t ≤ |deriv (v x) t| * (‖gradient (fun y ↦ φ y t) x‖ *
                  ‖gradient (fun y ↦ v y t) x‖) := ha.trans hb
              _ = _ := by ring
          have hcg : ‖gradient (fun y ↦ φ y t) x‖ * |deriv (v x) t| *
                ‖gradient (fun y ↦ v y t) x‖ ≤
              (C_φ * R⁻¹) * φ x t ^ ((3 * p + 1) / (4 * p)) * |deriv (v x) t| *
                ‖gradient (fun y ↦ v y t) x‖ := by
            have := mul_le_mul_of_nonneg_right (hφ_grad x t) (mul_nonneg
              (abs_nonneg (deriv (v x) t)) (norm_nonneg (gradient (fun y ↦ v y t) x)))
            linarith
          have hpt := hpt_vg (φ := φ x t) (v := v x t) (g := ‖gradient (fun y ↦ v y t) x‖)
            (vt := deriv (v x) t) (cR := C_φ * R⁻¹) (hφ_rng x t).1 (hv_pos x hx t ht)
            (norm_nonneg (gradient (fun y ↦ v y t) x)) (by positivity)
          have hG3 : G3a x t = 1 / 8 * (φ x t * deriv (v x) t ^ 2) +
              ε * (φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
              ε * (φ x t * v x t ^ (2 * p)) := rfl
          linarith [hin, hcg, hpt, hG3]
      have hneg_eq : (∫ t in I₀, ∫ x in Ω, F3a x t) =
          -(∫ t in I₀, ∫ x in Ω,
            deriv (v x) t * ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ v y t) x⟫_ℝ) := by
        rw [mkP F3a cF3a zF3a,
          mkP (fun x t ↦ deriv (v x) t * ⟪gradient (fun y ↦ φ y t) x, gradient (fun y ↦ v y t) x⟫_ℝ)
            (hv_dt.fun_mul (hφg_c0.inner hv_grad))
            (fun x t h ↦ by simp [gradient_φ_eq_zero_of_notMem x t h]), ← integral_neg]
        rfl
      rw [hneg_eq, mkP G3a cG3a zG3a] at hm
      have iVt := mkI fVt cVt zVt; have iI := mkI fI cI zI; have iL := mkI fL cL zL
      have i12 : Integrable (fun z ↦ (1 / 8 : ℝ) * Function.uncurry fVt z +
          ε * Function.uncurry fI z) volume := (iVt.const_mul _).add (iI.const_mul _)
      have hG_eq : ∫ z, Function.uncurry G3a z =
          ∫ z, ((1 / 8 : ℝ) * Function.uncurry fVt z + ε * Function.uncurry fI z) +
            ε * Function.uncurry fL z := rfl
      rw [hG_eq, integral_add i12 (iL.const_mul _),
        integral_add (iVt.const_mul _) (iI.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        ← mkP fVt cVt zVt, ← mkP fI cI zI, ← mkP fL cL zL] at hm
      have hpow : (C_φ * R⁻¹) ^ (4 * p / (p - 1)) =
          C_φ ^ (4 * p / (p - 1)) * R ^ (-(4 * p) / (p - 1)) := by
        rw [Real.mul_rpow hC_φ.le (inv_nonneg.mpr hR.le), hR1_eq]
      rw [hpow] at hm
      linarith [hm]
    have h3b : (1 / 2 : ℝ) * (∫ t in I₀, ∫ x in Ω,
          deriv (φ x) t * ‖gradient (fun y ↦ v y t) x‖ ^ 2) ≤
        ε * I + ε * L +
          (Cs1 * ((1 / 2 : ℝ) * C_φ) ^ (2 * p / (p - 1))) * (volume I₀).toReal *
            (volume Ω).toReal * R ^ (-(4 * p) / (p - 1)) := by
      let F3b := fun x t ↦ (1 / 2 : ℝ) * (deriv (φ x) t * ‖gradient (fun y ↦ v y t) x‖ ^ 2)
      let G3b := fun x t ↦ ε * fI x t + ε * fL x t
      have cF3b : ContinuousOn (Function.uncurry F3b) (Ω ×ˢ I₀) :=
        continuousOn_const.fun_mul (hφdt_c0.fun_mul (hv_grad.norm.fun_pow 2))
      have zF3b (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : F3b x t = 0 := by
        simp [F3b, deriv_φ_eq_zero_of_notMem x t h]
      have cG3b : ContinuousOn (Function.uncurry G3b) (Ω ×ˢ I₀) :=
        (continuousOn_const.fun_mul cI).fun_add (continuousOn_const.fun_mul cL)
      have zG3b (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G3b x t = 0 := by
        simp [G3b, zI x t h, zL x t h]
      have hm := setIntegral_time_space_le_add_const Metric.isOpen_ball hΩ_lt isOpen_Ioo hI₀_lt
        hφ_cpt hφ_supp (Cs1 * ((1 / 2 : ℝ) * C_φ * R ^ (-2 : ℝ)) ^ (2 * p / (p - 1)))
        cF3b cG3b zF3b zG3b fun x hx t ht ↦ by
          have hin : F3b x t ≤
              ((1 / 2 : ℝ) * C_φ * R ^ (-2 : ℝ)) * φ x t ^ ((p + 1) / (2 * p)) *
                ‖gradient (fun y ↦ v y t) x‖ ^ 2 := by
            have ha := le_abs_self (deriv (φ x) t)
            have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (ha.trans (hφ_dt x t)) (sq_nonneg ‖gradient (fun y ↦ v y t) x‖))
              (by norm_num : (0 : ℝ) ≤ 1 / 2)
            have hF : F3b x t = 1 / 2 * (deriv (φ x) t * ‖gradient (fun y ↦ v y t) x‖ ^ 2) := rfl
            linarith
          have hpt := hpt_sq (φ := φ x t) (v := v x t) (g := ‖gradient (fun y ↦ v y t) x‖)
            (cR2 := (1 / 2 : ℝ) * C_φ * R ^ (-2 : ℝ)) (hφ_rng x t).1 (hv_pos x hx t ht)
            (norm_nonneg (gradient (fun y ↦ v y t) x)) (by positivity)
          have hG3 : G3b x t =
              ε * (φ x t * v x t ^ (-2 : ℝ) * ‖gradient (fun y ↦ v y t) x‖ ^ 4) +
                ε * (φ x t * v x t ^ (2 * p)) := rfl
          linarith [hin, hpt, hG3]
      have hl_eq : (∫ t in I₀, ∫ x in Ω, F3b x t) =
          (1 / 2 : ℝ) * ∫ t in I₀, ∫ x in Ω, deriv (φ x) t * ‖gradient (fun y ↦ v y t) x‖ ^ 2 := by
        rw [mkP F3b cF3b zF3b,
          mkP (fun x t ↦ deriv (φ x) t * ‖gradient (fun y ↦ v y t) x‖ ^ 2)
            (hφdt_c0.fun_mul (hv_grad.norm.fun_pow 2))
            (fun x t h ↦ by simp [deriv_φ_eq_zero_of_notMem x t h]), ← integral_const_mul]
        rfl
      rw [hl_eq, mkP G3b cG3b zG3b] at hm
      have iI := mkI fI cI zI; have iL := mkI fL cL zL
      have hG_eq : ∫ z, Function.uncurry G3b z =
          ∫ z, ε * Function.uncurry fI z + ε * Function.uncurry fL z := rfl
      rw [hG_eq, integral_add (iI.const_mul _) (iL.const_mul _),
        integral_const_mul, integral_const_mul, ← mkP fI cI zI, ← mkP fL cL zL] at hm
      have hpow : ((1 / 2 : ℝ) * C_φ * R ^ (-2 : ℝ)) ^ (2 * p / (p - 1)) =
          ((1 / 2 : ℝ) * C_φ) ^ (2 * p / (p - 1)) * R ^ (-(4 * p) / (p - 1)) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ (1 / 2 : ℝ) * C_φ) (Real.rpow_nonneg hR.le _),
          hR2_eq]
      rw [hpow] at hm
      linarith [hm]
    linarith [hsplit, h3a, h3b]
  have hB4 : (∫ t in I₀, ∫ x in Ω, A4 x t) ≤ (1 / 4 : ℝ) * Vt + 2 * F2 := by
    let G4 := fun x t ↦ (1 / 4 : ℝ) * fVt x t + 2 * fF2 x t
    have cG4 : ContinuousOn (Function.uncurry G4) (Ω ×ˢ I₀) :=
      (continuousOn_const.fun_mul cVt).fun_add (continuousOn_const.fun_mul cF2)
    have zG4 (x t) (h : (x, t) ∉ tsupport (Function.uncurry φ)) : G4 x t = 0 := by
      simp [G4, zVt x t h, zF2 x t h]
    have hm := setIntegral_time_space_mono Metric.isOpen_ball isOpen_Ioo hφ_cpt hφ_supp cA4 cG4 zA4
      zG4 fun x hx t ht ↦ by
        have h1 := young_two (a := deriv (v x) t) (b := f_θ x t) (by norm_num : (0 : ℝ) < 1 / 4)
        have hφ_nn := (hφ_rng x t).1
        have h2 := mul_le_mul_of_nonneg_left h1 hφ_nn
        have hc4 : 1 / (4 * (1 / 4 : ℝ)) = 1 := by norm_num
        rw [hc4] at h2
        have hff : φ x t * f_θ x t ^ 2 ≤ 2 * fF2 x t := by
          have : 0 ≤ fF2 x t := mul_nonneg hφ_nn (sq_nonneg _)
          dsimp only [fF2] at this ⊢; linarith
        calc A4 x t = φ x t * (deriv (v x) t * f_θ x t) := by dsimp only [A4]; ring
          _ ≤ φ x t * (1 / 4 * deriv (v x) t ^ 2 + 1 * f_θ x t ^ 2) := h2
          _ = 1 / 4 * fVt x t + φ x t * f_θ x t ^ 2 := by dsimp only [fVt]; ring
          _ ≤ 1 / 4 * fVt x t + 2 * fF2 x t := by linarith [hff]
          _ = G4 x t := by dsimp only [G4]
    rw [mkP G4 cG4 zG4] at hm
    have iVt := mkI fVt cVt zVt; have iF2 := mkI fF2 cF2 zF2
    have hG_eq : ∫ z, Function.uncurry G4 z =
        ∫ z, (1 / 4 : ℝ) * Function.uncurry fVt z + 2 * Function.uncurry fF2 z := rfl
    rw [hG_eq, integral_add (iVt.const_mul _) (iF2.const_mul _),
      integral_const_mul, integral_const_mul, ← mkP fVt cVt zVt, ← mkP fF2 cF2 zF2] at hm
    linarith [hm]
  have hcomb : Vt / 2 ≤
      ε * (1 / (p + 1) + 4) * I + ε * (1 / (p + 1) + 4) * L +
        2 * Cm1 * M ^ (2 * (p + 1) / p) * I +
        (C_R / 2) * (volume I₀).toReal * (volume Ω).toReal * R ^ (-(4 * p) / (p - 1)) +
        2 * F2 := by
    have hL_bd : (1 / (p + 1)) * ε * L + 2 * ε * L + 2 * ε * L ≤
        ε * (1 / (p + 1) + 4) * L := by
      have : (1 / (p + 1)) * ε * L + 2 * ε * L + 2 * ε * L = ε * (1 / (p + 1) + 4) * L := by ring
      linarith
    have hI_bd : 2 * ε * I ≤ ε * (1 / (p + 1) + 4) * I := by
      have h2le : (2 : ℝ) ≤ 1 / (p + 1) + 4 := by
        have : (0 : ℝ) ≤ 1 / (p + 1) := by positivity
        linarith
      calc 2 * ε * I = ε * 2 * I := by ring
        _ ≤ ε * (1 / (p + 1) + 4) * I :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2le hε.le) hI_nn
    have hCR_eq : (1 / (p + 1)) * Cd1 * C_φ ^ (2 * p / (p - 1)) +
        (Cv1 * C_φ ^ (4 * p / (p - 1)) + Cs1 * ((1 / 2 : ℝ) * C_φ) ^ (2 * p / (p - 1))) =
        C_R / 2 := by dsimp [C_R]; ring
    linarith [hVt_split, hB1, hB2, hB3, hB4, hL_bd, hI_bd, hCR_eq]
  change Vt ≤ ε * C_I * I + ε * C_I * L + C_M * M ^ (2 * (p + 1) / p) * I +
    C_R * (volume I₀).toReal * (volume Ω).toReal * R ^ (-(4 * p) / (p - 1)) + C_f * F2
  have hC_I_eq : 2 * (ε * (1 / (p + 1) + 4)) = ε * C_I := by dsimp [C_I]; ring
  have hC_M_eq : 2 * (2 * Cm1) = C_M := by dsimp [C_M]; ring
  have hC_f_eq : (2 : ℝ) * 2 = C_f := by dsimp [C_f]; ring
  linarith [hcomb, hC_I_eq, hC_M_eq, hC_f_eq]

end VtIntegralBound

end Papers.arxiv_2408_02893
