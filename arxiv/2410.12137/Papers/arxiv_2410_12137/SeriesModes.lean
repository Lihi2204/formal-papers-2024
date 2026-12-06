module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo-Yong Long, "Boundary behavior of
   alppha-harmonic functions and their Riesz-Fejer inequalities", arXiv:2410.12137,
   https://arxiv.org/abs/2410.12137. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12137.Defs
public import Papers.arxiv_2410_12137.Preliminaries

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hypergeometric Basis Modes for $\alpha$-Harmonic Functions

This module defines the hypergeometric basis modes and series expansion (eqs. (1.5)–(1.6)) of
Olofsson (2014), cited in Section 1.0 of Bo-Yong Long's paper *Boundary behavior of
$\alpha$-harmonic functions and their Riesz-Fejér inequalities* (`arXiv:2410.12137`), proves the
equivalence of the root-test growth condition (1.6) with geometric-weight summability on $[0, 1)$,
and establishes that each individual basis mode $w_{\alpha, n}^+(z)$ and $w_{\alpha, n}^-(z)$ is
$C^\infty$ and $\alpha$-harmonic on $\mathbb{D}$.

## Main declarations

* `Papers.arxiv_2410_12137.alphaRadialBasis`, `Papers.arxiv_2410_12137.alphaModePos`,
  `Papers.arxiv_2410_12137.alphaModeNeg`, `Papers.arxiv_2410_12137.alphaSeries`:
  the hypergeometric radial basis functions, complex modes, and series expansion (1.5).
* `Papers.arxiv_2410_12137.alphaSeriesGrowthCond`,
  `Papers.arxiv_2410_12137.alphaSeriesGrowthCond_iff_summable`: the root-test condition (1.6)
  and its equivalence with geometric-weight summability on $[0, 1)$.
* `Papers.arxiv_2410_12137.isAlphaHarmonic_star_comp`,
  `Papers.arxiv_2410_12137.isAlphaHarmonic_alphaModePos`,
  `Papers.arxiv_2410_12137.isAlphaHarmonic_alphaModeNeg`: complex conjugation invariance
  and $\alpha$-harmonicity of each individual basis mode on $\mathbb{D}$.

## Source correspondence

Source: `main.tex` (`arXiv:2410.12137`):
* Section 1.0 (`Theorem A`, `\label{1.5}`–`\label{1.6}`): `alphaRadialBasis`, `alphaModePos`,
  `alphaModeNeg`, `alphaSeries`, `alphaSeriesGrowthCond`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_12137

open Complex Filter Finset Gradient InnerProductSpace Metric MeasureTheory Polynomial Real Set
open scoped Nat Real Topology

/-! ### Hypergeometric basis modes and series expansion (eqs. (1.5)–(1.6)) -/

/-- The radial hypergeometric basis function
$\phi_{\alpha, n}(r) = {}_2F_1(-\alpha/2, n - \alpha/2; n + 1; r^2)\, r^n$
for $n \in \mathbb{N}$. -/
def alphaRadialBasis (α : ℝ) (n : ℕ) (r : ℝ) : ℝ :=
  ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (r ^ 2) * r ^ n

/-- Unfolding lemma for `alphaRadialBasis`. -/
theorem alphaRadialBasis_def (α : ℝ) (n : ℕ) (r : ℝ) :
    alphaRadialBasis α n r =
      ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (r ^ 2) * r ^ n :=
  rfl

/-- The positive-frequency complex basis mode
$w_{\alpha, n}^+(z) = {}_2F_1(-\alpha/2, n - \alpha/2; n + 1; \|z\|^2)\, z^n$. -/
def alphaModePos (α : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ((ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (‖z‖ ^ 2) : ℝ) : ℂ) *
    z ^ n

/-- Unfolding lemma for `alphaModePos`. -/
theorem alphaModePos_def (α : ℝ) (n : ℕ) (z : ℂ) :
    alphaModePos α n z =
      ((ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (‖z‖ ^ 2) : ℝ) : ℂ) *
        z ^ n :=
  rfl

/-- The negative-frequency complex basis mode
$w_{\alpha, n}^-(z) = {}_2F_1(-\alpha/2, n - \alpha/2; n + 1; \|z\|^2)\, \bar{z}^n$. -/
def alphaModeNeg (α : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ((ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (‖z‖ ^ 2) : ℝ) : ℂ) *
    (starRingEnd ℂ z) ^ n

/-- Unfolding lemma for `alphaModeNeg`. -/
theorem alphaModeNeg_def (α : ℝ) (n : ℕ) (z : ℂ) :
    alphaModeNeg α n z =
      ((ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) (‖z‖ ^ 2) : ℝ) : ℂ) *
        (starRingEnd ℂ z) ^ n :=
  rfl

/-- The hypergeometric series expansion (eq. (1.5)):
$$S_\alpha[c](z) = \sum_{n=0}^\infty c_n \,{}_2F_1\!\left(-\frac{\alpha}{2}, n - \frac{\alpha}{2};
  n + 1; \|z\|^2\right) z^n + \sum_{n=1}^\infty c_{-n} \,{}_2F_1\!\left(-\frac{\alpha}{2},
  n - \frac{\alpha}{2}; n + 1; \|z\|^2\right) \bar{z}^n.$$ -/
def alphaSeries (α : ℝ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  (∑' n : ℕ, c n * alphaModePos α n z) +
    (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * alphaModeNeg α (n + 1) z)

/-- Unfolding lemma for `alphaSeries`. -/
theorem alphaSeries_def (α : ℝ) (c : ℤ → ℂ) (z : ℂ) :
    alphaSeries α c z =
      (∑' n : ℕ, c n * alphaModePos α n z) +
        (∑' n : ℕ, c (-((n + 1 : ℕ) : ℤ)) * alphaModeNeg α (n + 1) z) :=
  rfl

/-- The root-test growth condition (eq. (1.6)) in `EReal`:
$\limsup_{n \to \infty} (\max(|c_n|, |c_{-n}|))^{1/n} \le 1$. -/
def alphaSeriesGrowthCond (c : ℤ → ℂ) : Prop :=
  Filter.limsup (fun n : ℕ ↦ (((max ‖c n‖ ‖c (-((n : ℤ)))‖) ^ ((n : ℝ)⁻¹) : ℝ) : EReal))
    Filter.atTop ≤ 1

/-- Unfolding lemma for `alphaSeriesGrowthCond`. -/
theorem alphaSeriesGrowthCond_def (c : ℤ → ℂ) :
    alphaSeriesGrowthCond c =
      (Filter.limsup (fun n : ℕ ↦ (((max ‖c n‖ ‖c (-((n : ℤ)))‖) ^ ((n : ℝ)⁻¹) : ℝ) : EReal))
        Filter.atTop ≤ 1) :=
  rfl

/-! ### Root-test growth equivalence -/

/-- The root-test growth condition (eq. (1.6)) holds if and only if
$\sum_{n=0}^\infty |c_n| r^n < \infty$ and $\sum_{n=0}^\infty |c_{-n}| r^n < \infty$ for every
$r \in [0, 1)$. -/
theorem alphaSeriesGrowthCond_iff_summable (c : ℤ → ℂ) :
    alphaSeriesGrowthCond c ↔
      ∀ r : ℝ, 0 ≤ r → r < 1 →
        Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) ∧ Summable (fun n : ℕ ↦ ‖c (-((n : ℤ)))‖ * r ^ n) := by
  let a : ℕ → ℝ := fun n ↦ (max ‖c n‖ ‖c (-((n : ℤ)))‖) ^ ((n : ℝ)⁻¹)
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦
    Real.rpow_nonneg (le_max_of_le_left (norm_nonneg _)) _
  constructor
  · intro hlim r hr0 hr1
    by_cases hr_zero : r = 0
    · subst hr_zero
      refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_,
        summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_⟩
      · have hn0 : n ≠ 0 := Finset.mem_singleton.not.mp hn
        simp [hn0]
      · have hn0 : n ≠ 0 := Finset.mem_singleton.not.mp hn
        simp [hn0]
    · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr_zero)
      set q : ℝ := (r + 1) / 2
      have hq_pos : 0 < q := by dsimp only [q]; linarith
      have hrq : r < q := by dsimp only [q]; linarith
      have hq1 : q < 1 := by dsimp only [q]; linarith
      have h1q : 1 < q⁻¹ := (one_lt_inv₀ hq_pos).mpr hq1
      have hev : ∀ᶠ n : ℕ in Filter.atTop, a n < q⁻¹ := by
        have h1q_ereal : (1 : EReal) < ((q⁻¹ : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr h1q
        have hlt : Filter.limsup (fun n : ℕ ↦ (a n : EReal)) Filter.atTop <
            ((q⁻¹ : ℝ) : EReal) := lt_of_le_of_lt hlim h1q_ereal
        refine (Filter.eventually_lt_of_limsup_lt hlt).mono fun n hn ↦ ?_
        exact EReal.coe_lt_coe_iff.mp hn
      have hdom : Summable (fun n : ℕ ↦ (r / q) ^ n) :=
        summable_geometric_of_lt_one (div_nonneg hr0 hq_pos.le) ((div_lt_one hq_pos).mpr hrq)
      have hbound_ev : ∀ᶠ n : ℕ in Filter.atTop,
          max ‖c n‖ ‖c (-((n : ℤ)))‖ * r ^ n ≤ (r / q) ^ n := by
        filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
        have hmax_le : max ‖c n‖ ‖c (-((n : ℤ)))‖ ≤ (q⁻¹) ^ n := by
          have hpow := Real.rpow_le_rpow (ha_nonneg n) hn.le hn_pos.le
          dsimp only [a] at hpow
          rw [← Real.rpow_mul (le_max_of_le_left (norm_nonneg _)), inv_mul_cancel₀ hn_ne,
            Real.rpow_one, Real.rpow_natCast] at hpow
          exact hpow
        calc max ‖c n‖ ‖c (-((n : ℤ)))‖ * r ^ n ≤ (q⁻¹) ^ n * r ^ n := by gcongr
          _ = (r / q) ^ n := by rw [← mul_pow, div_eq_inv_mul]
      refine ⟨Summable.of_norm_bounded_eventually hdom
          (Nat.cofinite_eq_atTop ▸ hbound_ev.mono fun n hn ↦ ?_),
        Summable.of_norm_bounded_eventually hdom
          (Nat.cofinite_eq_atTop ▸ hbound_ev.mono fun n hn ↦ ?_)⟩
      · rw [Real.norm_of_nonneg (by positivity)]
        exact le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hn
      · rw [Real.norm_of_nonneg (by positivity)]
        exact le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hn
  · intro hsum
    rw [alphaSeriesGrowthCond_def, Filter.limsup_le_iff]
    intro z hz
    induction z using EReal.rec with
    | bot => simp at hz
    | coe B =>
      have hB1 : (1 : ℝ) < B := EReal.coe_lt_coe_iff.mp hz
      set q : ℝ := (1 + B) / 2
      have h1q : 1 < q := by dsimp only [q]; linarith
      have hqB : q < B := by dsimp only [q]; linarith
      have hq_pos : 0 < q := by linarith
      set r : ℝ := q⁻¹
      have hr0 : 0 ≤ r := inv_nonneg.mpr hq_pos.le
      have hr1 : r < 1 := inv_lt_one_of_one_lt₀ h1q
      obtain ⟨hs1, hs2⟩ := hsum r hr0 hr1
      have h1_ev := hs1.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
      have h2_ev := hs2.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)
      filter_upwards [Nat.cofinite_eq_atTop ▸ h1_ev, Nat.cofinite_eq_atTop ▸ h2_ev,
        eventually_ge_atTop 1] with n hn1 hn2 hn_ge1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hmax1 : max ‖c n‖ ‖c (-((n : ℤ)))‖ * r ^ n ≤ 1 := by
        rw [max_mul_of_nonneg _ _ (pow_nonneg hr0 n)]
        exact max_le hn1.le hn2.le
      have hmax_le : max ‖c n‖ ‖c (-((n : ℤ)))‖ ≤ q ^ n := by
        calc max ‖c n‖ ‖c (-((n : ℤ)))‖
            = (max ‖c n‖ ‖c (-((n : ℤ)))‖ * r ^ n) * q ^ n := by
              dsimp only [r]
              rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hq_pos.ne', one_pow, mul_one]
          _ ≤ 1 * q ^ n := by gcongr
          _ = q ^ n := one_mul _
      have ha_le : a n ≤ q := by
        have hpow := Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg _)) hmax_le
          (inv_nonneg.mpr hn_pos.le)
        dsimp only [a]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le,
          mul_inv_cancel₀ hn_ne, Real.rpow_one] at hpow
        exact hpow
      have ha_lt : a n < B := lt_of_le_of_lt ha_le hqB
      exact EReal.coe_lt_coe_iff.mpr ha_lt
    | top => exact Filter.Eventually.of_forall fun n ↦ EReal.coe_lt_top _

/-! ### $\alpha$-Harmonicity of individual basis modes -/

/-- Complex conjugation preserves $\alpha$-harmonicity on $\mathbb{D}$. -/
theorem isAlphaHarmonic_star_comp {α : ℝ} {u : ℂ → ℂ} (hu : IsAlphaHarmonic α u) :
    IsAlphaHarmonic α (fun z ↦ star (u z)) := by
  let conjCLM : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : (fun z ↦ star (u z)) = conjCLM ∘ u := rfl
  have hcd : ContDiffOn ℝ 2 (fun z ↦ star (u z)) unitDisk :=
    conjCLM.contDiff.comp_contDiffOn hu.1
  refine ⟨hcd, fun z hz ↦ ?_⟩
  rw [alphaOperator_eq_zero_iff α _ hz]
  have hu_eq := (alphaOperator_eq_zero_iff α u hz).mp (hu.2 z hz)
  have hu_diff : DifferentiableAt ℝ u z :=
    (hu.1 z hz).differentiableWithinAt two_ne_zero |>.differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
  have hfd_eq : fderiv ℝ (fun w ↦ star (u w)) z z = star (fderiv ℝ u z z) := by
    rw [hcomp, fderiv_comp z conjCLM.differentiableAt hu_diff, conjCLM.fderiv]
    rfl
  have hlap_eq : Laplacian.laplacian (fun w ↦ star (u w)) z = star (Laplacian.laplacian u z) := by
    have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ u) z :=
      ((hu.1 z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    have hfd_star_cd : ContDiffAt ℝ 1 (fderiv ℝ (fun w ↦ star (u w))) z :=
      ((hcd z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
        (hfd_star_cd.differentiableAt one_ne_zero),
      TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
        (hfd_cd.differentiableAt one_ne_zero)]
    have hdir : ∀ v : ℂ,
        fderiv ℝ (fun w ↦ fderiv ℝ (fun y ↦ star (u y)) w v) z v =
          star (fderiv ℝ (fun w ↦ fderiv ℝ u w v) z v) := by
      intro v
      have hfn : (fun w ↦ fderiv ℝ (fun y ↦ star (u y)) w v) =
          conjCLM ∘ (fun w ↦ fderiv ℝ u w v) := by
        ext w
        by_cases hw : DifferentiableAt ℝ u w
        · rw [hcomp, fderiv_comp w conjCLM.differentiableAt hw, conjCLM.fderiv]
          rfl
        · have hnot : ¬ DifferentiableAt ℝ (fun y ↦ star (u y)) w := by
            intro hd
            apply hw
            have h1 := Complex.conjLIE.symm.differentiableAt.comp w hd
            convert h1 using 1
            ext y; simp
          dsimp only [Function.comp_apply]
          rw [fderiv_zero_of_not_differentiableAt hw, fderiv_zero_of_not_differentiableAt hnot]
          simp
      have hvd : DifferentiableAt ℝ (fun w ↦ fderiv ℝ u w v) z :=
        (hfd_cd.differentiableAt one_ne_zero).clm_apply (differentiableAt_const v)
      rw [hfn, fderiv_comp z conjCLM.differentiableAt hvd, conjCLM.fderiv]
      rfl
    rw [hdir 1, hdir Complex.I, ← star_add]
  rw [hfd_eq, hlap_eq]
  have hcongr := congrArg star hu_eq
  simpa using hcongr

private theorem hasStrictFDerivAt_norm_sq_complex (z : ℂ) :
    HasStrictFDerivAt (fun w : ℂ ↦ ‖w‖ ^ 2) ((2 : ℝ) • innerSL ℝ z) z := by
  have h := (hasStrictFDerivAt_id z).inner ℝ (hasStrictFDerivAt_id z)
  have hfn : (fun t : ℂ ↦ ⟪id t, id t⟫_ℝ) = fun w : ℂ ↦ ‖w‖ ^ 2 := by
    ext w; exact real_inner_self_eq_norm_sq w
  have hder : fderivInnerCLM ℝ (id z, id z) ∘SL
      ((ContinuousLinearMap.id ℝ ℂ).prod (ContinuousLinearMap.id ℝ ℂ)) =
      (2 : ℝ) • innerSL ℝ z := by
    ext v; simp [real_inner_comm, two_mul]
  rwa [hfn, hder] at h

/-- Each positive-frequency mode
$w_{\alpha, n}^+(z) = {}_2F_1(-\alpha/2, n-\alpha/2; n+1; \|z\|^2) z^n$
is $C^\infty$ and $\alpha$-harmonic on $\mathbb{D}$. -/
theorem isAlphaHarmonic_alphaModePos (α : ℝ) (n : ℕ) :
    IsAlphaHarmonic α (alphaModePos α n) := by
  obtain ⟨F, hF_eq⟩ : ∃ F : ℝ → ℝ,
      F = ordinaryHypergeometric (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hF_an : AnalyticOnNhd ℝ F (Metric.ball (0 : ℝ) 1) := by
    rw [hF_eq]
    exact TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (-(α / 2)) ((n : ℝ) - α / 2) ((n : ℝ) + 1)
  have hq_cd : ContDiff ℝ ⊤ (fun w : ℂ ↦ ‖w‖ ^ 2) := contDiff_id.norm_sq ℝ
  have hrad_cd : ContDiffOn ℝ ⊤ (fun w : ℂ ↦ (F (‖w‖ ^ 2) : ℂ)) unitDisk := by
    intro w hw
    have hball : ‖w‖ ^ 2 ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
      have := mem_unitDisk_iff.mp hw
      nlinarith [norm_nonneg w]
    have hF_cd : ContDiffAt ℝ ⊤ F (‖w‖ ^ 2) := (hF_an _ hball).contDiffAt
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp w
      (hF_cd.comp w (hq_cd.contDiffAt (x := w)))).contDiffWithinAt
  have hmode_eq : alphaModePos α n = fun w : ℂ ↦ (F (‖w‖ ^ 2) : ℂ) * w ^ n := by
    ext w; simp [alphaModePos, hF_eq]
  have hcd_top : ContDiffOn ℝ ⊤ (alphaModePos α n) unitDisk := by
    rw [hmode_eq]
    exact hrad_cd.mul ((contDiff_id.pow n).contDiffOn)
  refine ⟨hcd_top.of_le (by norm_num), fun z hz ↦ ?_⟩
  rw [alphaOperator_eq_zero_iff α _ hz]
  have hball_z : ‖z‖ ^ 2 ∈ Metric.ball (0 : ℝ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
    have := mem_unitDisk_iff.mp hz
    nlinarith [norm_nonneg z]
  have hF_an_z : AnalyticAt ℝ F (‖z‖ ^ 2) := hF_an _ hball_z
  have hF_diff_nhds : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ F (‖w‖ ^ 2) := by
    have hmem : {w : ℂ | ‖w‖ ^ 2 ∈ Metric.ball (0 : ℝ) 1} ∈ 𝓝 z :=
      (continuous_norm.pow 2).continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hball_z)
    exact Filter.Eventually.mono hmem fun w hw ↦ (hF_an _ hw).differentiableAt
  have hfd_formula : ∀ᶠ w in 𝓝 z, ∀ v : ℂ,
      fderiv ℝ (alphaModePos α n) w v =
        ((2 * ⟪w, v⟫_ℝ * deriv F (‖w‖ ^ 2) : ℝ) : ℂ) * w ^ n +
          ((F (‖w‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * w ^ (n - 1) * v) := by
    refine hF_diff_nhds.mono fun w hwF v ↦ ?_
    have hq_fd := (hasStrictFDerivAt_norm_sq_complex w).hasFDerivAt
    have hFq_fd : HasFDerivAt (fun y : ℂ ↦ (F (‖y‖ ^ 2) : ℂ))
        (Complex.ofRealCLM.comp ((deriv F (‖w‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ w))) w :=
      Complex.ofRealCLM.hasFDerivAt.comp w (hwF.hasDerivAt.comp_hasFDerivAt w hq_fd)
    have hpow_fd : HasFDerivAt (fun y : ℂ ↦ y ^ n)
        (((n : ℂ) * w ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ) w := by
      have h1 := (hasDerivAt_pow n w).hasFDerivAt.restrictScalars ℝ
      have hder : ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * w ^ (n - 1))) =
          ((n : ℂ) * w ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ := by
        ext u; simp [mul_comm]
      rwa [hder] at h1
    have hmul_fd : HasFDerivAt (alphaModePos α n)
        (((F (‖w‖ ^ 2) : ℝ) : ℂ) • (((n : ℂ) * w ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ) +
          w ^ n • (Complex.ofRealCLM.comp ((deriv F (‖w‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ w)))) w := by
      rw [hmode_eq]
      exact hFq_fd.mul hpow_fd
    rw [hmul_fd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hfd_z : fderiv ℝ (alphaModePos α n) z z =
      ((2 * ‖z‖ ^ 2 * deriv F (‖z‖ ^ 2) + (n : ℝ) * F (‖z‖ ^ 2) : ℝ) : ℂ) * z ^ n := by
    rw [hfd_formula.self_of_nhds z, real_inner_self_eq_norm_sq]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Complex.ofReal_add,
        Complex.ofReal_mul, Complex.ofReal_one]
      have hpow : z ^ m * z = z ^ (m + 1) := by rw [pow_succ]
      linear_combination ((F (‖z‖ ^ 2) : ℝ) : ℂ) * ((m : ℂ) + 1) * hpow
  have hfd_cd : ContDiffAt ℝ 1 (fderiv ℝ (alphaModePos α n)) z :=
    ((hcd_top z hz).contDiffAt (Metric.isOpen_ball.mem_nhds hz)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ ⊤)
  have hdir_deriv : ∀ v : ℂ,
      fderiv ℝ (fun w ↦ fderiv ℝ (alphaModePos α n) w v) z v =
        ((2 * ‖v‖ ^ 2 * deriv F (‖z‖ ^ 2) +
            4 * ⟪z, v⟫_ℝ ^ 2 * deriv (deriv F) (‖z‖ ^ 2) : ℝ) : ℂ) * z ^ n +
          ((4 * ⟪z, v⟫_ℝ * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * z ^ (n - 1) * v) +
          ((F (‖z‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * v ^ 2) := by
    intro v
    have hev : (fun w ↦ fderiv ℝ (alphaModePos α n) w v) =ᶠ[𝓝 z]
        fun w ↦
          ((2 * ⟪w, v⟫_ℝ * deriv F (‖w‖ ^ 2) : ℝ) : ℂ) * w ^ n +
            ((F (‖w‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * w ^ (n - 1) * v) :=
      hfd_formula.mono fun w hw ↦ hw v
    rw [Filter.EventuallyEq.fderiv_eq hev]
    have hF'_an : AnalyticAt ℝ (deriv F) (‖z‖ ^ 2) := hF_an_z.deriv
    have hF'_diff : DifferentiableAt ℝ (deriv F) (‖z‖ ^ 2) := hF'_an.differentiableAt
    have hF_diff : DifferentiableAt ℝ F (‖z‖ ^ 2) := hF_an_z.differentiableAt
    have hq_fd := (hasStrictFDerivAt_norm_sq_complex z).hasFDerivAt
    have hF'q_fd : HasFDerivAt (fun w : ℂ ↦ ((deriv F (‖w‖ ^ 2) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (((deriv (deriv F) (‖z‖ ^ 2) : ℝ)) • ((2 : ℝ) • innerSL ℝ z))) z :=
      (Complex.ofRealCLM.hasFDerivAt (x := deriv F (‖z‖ ^ 2))).comp z
        (hF'_diff.hasDerivAt.comp_hasFDerivAt z hq_fd)
    have hFq_fd : HasFDerivAt (fun w : ℂ ↦ (F (‖w‖ ^ 2) : ℂ))
        (Complex.ofRealCLM.comp ((deriv F (‖z‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ z))) z :=
      (Complex.ofRealCLM.hasFDerivAt (x := F (‖z‖ ^ 2))).comp z
        (hF_diff.hasDerivAt.comp_hasFDerivAt z hq_fd)
    have hlin_fd : HasFDerivAt (fun w : ℂ ↦ ((2 * ⟪w, v⟫_ℝ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp ((2 : ℝ) • (innerSL ℝ v))) z := by
      have h1 : HasFDerivAt (fun w : ℂ ↦ 2 * ⟪w, v⟫_ℝ) ((2 : ℝ) • innerSL ℝ v) z := by
        simpa [real_inner_comm] using ((innerSL ℝ v).hasFDerivAt).const_mul (2 : ℝ)
      exact Complex.ofRealCLM.hasFDerivAt.comp z h1
    have hcoeff1_fd : HasFDerivAt
        (fun w : ℂ ↦ ((2 * ⟪w, v⟫_ℝ * deriv F (‖w‖ ^ 2) : ℝ) : ℂ))
        (((2 * ⟪z, v⟫_ℝ : ℝ) : ℂ) •
            (Complex.ofRealCLM.comp ((deriv (deriv F) (‖z‖ ^ 2)) • ((2 : ℝ) • innerSL ℝ z))) +
          ((deriv F (‖z‖ ^ 2) : ℝ) : ℂ) •
            (Complex.ofRealCLM.comp ((2 : ℝ) • innerSL ℝ v))) z := by
      simpa only [Complex.ofReal_mul] using hlin_fd.fun_mul hF'q_fd
    have hpow_fd : HasFDerivAt (fun w : ℂ ↦ w ^ n)
        (((n : ℂ) * z ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ) z := by
      have h1 := (hasDerivAt_pow n z).hasFDerivAt.restrictScalars ℝ
      have hder : ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ ((n : ℂ) * z ^ (n - 1))) =
          ((n : ℂ) * z ^ (n - 1)) • ContinuousLinearMap.id ℝ ℂ := by
        ext u; simp [mul_comm]
      rwa [hder] at h1
    have hterm1_fd := hcoeff1_fd.fun_mul hpow_fd
    have hpow2_fd : HasFDerivAt (fun w : ℂ ↦ (n : ℂ) * w ^ (n - 1) * v)
        ((((n : ℂ) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2))) * v) •
          ContinuousLinearMap.id ℝ ℂ) z := by
      have h1 := (((hasDerivAt_pow (n - 1) z).const_mul (n : ℂ)).mul_const v)
        |>.hasFDerivAt.restrictScalars ℝ
      rw [Nat.sub_sub] at h1
      have hder : ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ
            ((n : ℂ) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2)) * v)) =
          (((n : ℂ) * (((n - 1 : ℕ) : ℂ) * z ^ (n - 2))) * v) •
            ContinuousLinearMap.id ℝ ℂ := by
        ext u; simp [mul_comm]
      rwa [hder] at h1
    have hterm2_fd := hFq_fd.fun_mul hpow2_fd
    rw [(hterm1_fd.fun_add hterm2_fd).fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, real_inner_self_eq_norm_sq, real_inner_comm v z]
    norm_num; ring
  have hlap_z : Laplacian.laplacian (alphaModePos α n) z =
      ((4 * ‖z‖ ^ 2 * deriv (deriv F) (‖z‖ ^ 2) +
          4 * ((n : ℝ) + 1) * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * z ^ n := by
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I
      (hfd_cd.differentiableAt one_ne_zero), hdir_deriv 1, hdir_deriv Complex.I]
    have hnorm1 : ‖(1 : ℂ)‖ ^ 2 + ‖Complex.I‖ ^ 2 = 2 := by simp; norm_num
    have hre1 : ⟪z, (1 : ℂ)⟫_ℝ = z.re := by simp [Complex.inner]
    have him1 : ⟪z, Complex.I⟫_ℝ = z.im := by simp [Complex.inner]
    have hsq_sum : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      calc z.re ^ 2 + z.im ^ 2 = Complex.normSq z := by simp [Complex.normSq_apply, sq]
        _ = ‖z‖ ^ 2 := Complex.normSq_eq_norm_sq z
    have hI2 : (1 : ℂ) ^ 2 + Complex.I ^ 2 = 0 := by simp
    have hre_im_z : ((z.re : ℝ) : ℂ) * 1 + ((z.im : ℝ) : ℂ) * Complex.I = z := by
      simp [Complex.re_add_im]
    have hcross :
        ((4 * ⟪z, (1 : ℂ)⟫_ℝ * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * z ^ (n - 1) * 1) +
        ((4 * ⟪z, Complex.I⟫_ℝ * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * z ^ (n - 1) * Complex.I) =
        ((4 * (n : ℝ) * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * z ^ n := by
      rw [hre1, him1]
      rcases n with _ | m
      · simp
      · simp only [Nat.add_sub_cancel]
        have hpow : z ^ m * z = z ^ (m + 1) := by rw [pow_succ]
        have hfac : ((4 * z.re * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * (((m + 1 : ℕ) : ℂ) * z ^ m * 1) +
              ((4 * z.im * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * (((m + 1 : ℕ) : ℂ) * z ^ m * Complex.I) =
            ((4 * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * ((m + 1 : ℕ) : ℂ) * z ^ m *
              (((z.re : ℝ) : ℂ) * 1 + ((z.im : ℝ) : ℂ) * Complex.I) := by
          simp only [Complex.ofReal_mul]; ring
        rw [hfac, hre_im_z]
        have hfac2 : ((4 * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * ((m + 1 : ℕ) : ℂ) * z ^ m * z =
            ((4 * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * ((m + 1 : ℕ) : ℂ) * (z ^ m * z) := by ring
        rw [hfac2, hpow]
        simp only [Complex.ofReal_mul]; push_cast; ring
    have hthird :
        ((F (‖z‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * (1 : ℂ) ^ 2) +
        ((F (‖z‖ ^ 2) : ℝ) : ℂ) *
          ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * Complex.I ^ 2) = 0 := by
      calc _ = ((F (‖z‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2)) *
              ((1 : ℂ) ^ 2 + Complex.I ^ 2) := by ring
        _ = 0 := by rw [hI2, mul_zero]
    have hsplit_sum :
        ((2 * ‖(1 : ℂ)‖ ^ 2 * deriv F (‖z‖ ^ 2) +
            4 * ⟪z, (1 : ℂ)⟫_ℝ ^ 2 * deriv (deriv F) (‖z‖ ^ 2) : ℝ) : ℂ) * z ^ n +
          ((4 * ⟪z, (1 : ℂ)⟫_ℝ * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * z ^ (n - 1) * 1) +
          ((F (‖z‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * (1 : ℂ) ^ 2) +
        (((2 * ‖Complex.I‖ ^ 2 * deriv F (‖z‖ ^ 2) +
            4 * ⟪z, Complex.I⟫_ℝ ^ 2 * deriv (deriv F) (‖z‖ ^ 2) : ℝ) : ℂ) * z ^ n +
          ((4 * ⟪z, Complex.I⟫_ℝ * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) *
            ((n : ℂ) * z ^ (n - 1) * Complex.I) +
          ((F (‖z‖ ^ 2) : ℝ) : ℂ) *
            ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * Complex.I ^ 2)) =
        (((2 * (‖(1 : ℂ)‖ ^ 2 + ‖Complex.I‖ ^ 2) * deriv F (‖z‖ ^ 2) +
            4 * (⟪z, (1 : ℂ)⟫_ℝ ^ 2 + ⟪z, Complex.I⟫_ℝ ^ 2) * deriv (deriv F) (‖z‖ ^ 2) : ℝ) : ℂ) *
            z ^ n) +
          (((4 * ⟪z, (1 : ℂ)⟫_ℝ * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * z ^ (n - 1) * 1) +
            ((4 * ⟪z, Complex.I⟫_ℝ * deriv F (‖z‖ ^ 2) : ℝ) : ℂ) *
              ((n : ℂ) * z ^ (n - 1) * Complex.I)) +
          (((F (‖z‖ ^ 2) : ℝ) : ℂ) * ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * (1 : ℂ) ^ 2) +
            ((F (‖z‖ ^ 2) : ℝ) : ℂ) *
              ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * z ^ (n - 2) * Complex.I ^ 2)) := by
      simp only [Complex.ofReal_add, Complex.ofReal_mul]; ring
    rw [hsplit_sum, hcross, hthird, hnorm1, hre1, him1, hsq_sum, add_zero]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]; norm_num; ring
  rw [hlap_z, hfd_z, hmode_eq]
  have hode := ordinaryHypergeometric_ode (-(α / 2)) ((n : ℝ) - α / 2) (c := (n : ℝ) + 1)
    (fun m ↦ by positivity) (z := ‖z‖ ^ 2) (by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have := mem_unitDisk_iff.mp hz
      nlinarith [norm_nonneg z])
  rw [← hF_eq] at hode
  have hode_c :
      (((‖z‖ ^ 2 * (1 - ‖z‖ ^ 2) * deriv (deriv F) (‖z‖ ^ 2) +
          (((n : ℝ) + 1) - (-(α / 2) + ((n : ℝ) - α / 2) + 1) * ‖z‖ ^ 2) * deriv F (‖z‖ ^ 2) -
          (-(α / 2)) * ((n : ℝ) - α / 2) * F (‖z‖ ^ 2) : ℝ) : ℂ)) = 0 := by
    exact_mod_cast hode
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow] at hode_c ⊢
  linear_combination 4 * z ^ n * hode_c

/-- Each negative-frequency mode
$w_{\alpha, n}^-(z) = {}_2F_1(-\alpha/2, n-\alpha/2; n+1; \|z\|^2) \bar{z}^n$
is $C^\infty$ and $\alpha$-harmonic on $\mathbb{D}$. -/
theorem isAlphaHarmonic_alphaModeNeg (α : ℝ) (n : ℕ) :
    IsAlphaHarmonic α (alphaModeNeg α n) := by
  have hstar : alphaModeNeg α n = fun z ↦ star (alphaModePos α n z) := by
    ext z
    simp [alphaModeNeg, alphaModePos, mul_comm]
  rw [hstar]
  exact isAlphaHarmonic_star_comp (isAlphaHarmonic_alphaModePos α n)

end Papers.arxiv_2410_12137
