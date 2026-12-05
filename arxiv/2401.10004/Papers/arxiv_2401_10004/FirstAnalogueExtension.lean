module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "Continuous Analogues for the
   Pochhammer Symbol", arXiv:2401.10004, https://arxiv.org/abs/2401.10004. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10004.Defs

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2401_10004.FirstAnalogueAlgebra
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi

/-!
# Section 3: Continuous Extension and Series Expansions of the First Analogue

This module formalizes the real-analytic extension `\widetilde{r}(x, y, z)` of the first
continuous analogue of the Pochhammer symbol, its smoothness, infinite series representations, and
specializations from Section 3 (`\label{60124a}` through `\label{1812c}`) of Rafael Díaz,
*Continuous Analogues for the Pochhammer Symbol* (`arXiv:2401.10004`).

## Main declarations

* `Papers.«arxiv-2401.10004».rTildeCont_natCast`: agreement `\widetilde{r}(x, y, n) =
  \widetilde{r}(x, y, n)` at positive integers `1 ≤ n`.
* `Papers.«arxiv-2401.10004».contDiffOn_rTildeCont`: smoothness (`ContDiffOn ℝ ⊤`) on the open
  locus `0 < x`, `0 < y`, `0 < z`, `z ≠ 1`.
* `Papers.«arxiv-2401.10004».rTildeCont_eq_tsum_one`,
  `Papers.«arxiv-2401.10004».rTildeCont_eq_tsum_two`: infinite series representations
  (Theorem `\label{2012a}`).
* `Papers.«arxiv-2401.10004».rTildeCont_one_one_tsum_one`,
  `Papers.«arxiv-2401.10004».rTildeCont_one_one_tsum_two`,
  `Papers.«arxiv-2401.10004».rTildeCont_x_two_mul_x_inv_sq`,
  `Papers.«arxiv-2401.10004».rTildeCont_homog_y`,
  `Papers.«arxiv-2401.10004».rTildeCont_le_rpow_mul_exp`: specializations and upper bound
  (Example `\label{1812c}`).

## Source correspondence

* Formalizes Section 3 (Eq. (3), Theorem 12, and Example 13) of `main.tex`
  (`arXiv:2401.10004v2`).
* In Theorem 12 (first series formula) and Example 13(a), `rTildeCont_eq_tsum_one` and
  `rTildeCont_one_one_tsum_one` include the `(y (z - 1)^2 / (2x))^z` (respectively
  `((z - 1)^2 / 2)^z`) factor multiplying `1 / Γ(z)` in the expansion of
  `Q(z, y (z - 1)^2 / (2x))` (see `thm_2012a_unscaled_counterexample` and
  `README.md#formalization-notes`).
* Smoothness (`contDiffOn_rTildeCont`) holds on the open locus `0 < x`, `0 < y`, `0 < z`, `z ≠ 1`
  where the argument `y (z - 1)^2 / (2x)` is strictly positive (at `y = 0` or `z = 1` the fractional
  power `(y (z - 1)^2 / (2x))^z` has a branch singularity).
-/

@[expose] public section

namespace Papers.arxiv_2401_10004

open Filter MeasureTheory Set
open scoped ContDiff Nat Topology

/-! ### Continuous Extension Agreement, Smoothness, Theorem `\label{2012a}`, and
Example `\label{1812c}` -/

/-- Agreement `\widetilde{r}(x, y, n) = \widetilde{r}(x, y, n)` between `rTildeCont` and `rTilde`
at positive integers `1 ≤ n` for `0 < x` and `0 ≤ y`. -/
theorem rTildeCont_natCast {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    rTildeCont x y (n : ℝ) = rTilde x y n := by
  have hcast : ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn, Nat.cast_one]
  set u : ℝ := y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)
  have hu : 0 ≤ u := by positivity
  rw [rTildeCont_def, hcast, Real.regularizedUpperGamma_natCast (by omega : n ≠ 0) hu,
    Real.rpow_natCast, rTilde_eq_mul_truncExp x y (by omega) hx.ne', truncExp_def,
    Nat.sub_add_cancel hn]
  calc x ^ n * Real.exp u *
        (Real.exp (-u) * ∑ k ∈ Finset.range n, u ^ k / (k.factorial : ℝ))
      = x ^ n * (Real.exp u * Real.exp (-u)) *
          ∑ k ∈ Finset.range n, u ^ k / (k.factorial : ℝ) := by ring
    _ = x ^ n * ∑ k ∈ Finset.range n, u ^ k / (k.factorial : ℝ) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma ofReal_regularizedGamma_eq_tricomi {s u : ℝ} (hs : 0 < s) (hu : 0 ≤ u) :
    ((TauCeti.regularizedGamma s u : ℝ) : ℂ) =
      (u : ℂ) ^ (s : ℂ) * Complex.tricomiIncompleteGamma (s : ℂ) (u : ℂ) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hs.ne')]
  have hs_re : 0 < (s : ℂ).re := by simpa using hs
  rw [TauCeti.regularizedGamma_eq_div, Complex.ofReal_div,
    TauCeti.ofReal_lowerIncompleteGamma_eq_partialGamma hu_pos.le,
    Complex.tricomiIncompleteGamma_eq_integral hs_re (u : ℂ), Complex.Gamma_ofReal, div_eq_mul_inv]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun v : ℝ ↦ (v : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-(v : ℂ))) (a := 0) (b := 1) hu_pos.ne'
  simp only [mul_zero, mul_one, Complex.real_smul] at hsub
  have hint :
      ∫ t in (0 : ℝ)..1, (t : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-((u : ℂ) * (t : ℂ))) =
        ((u : ℂ) ^ (s : ℂ))⁻¹ * Complex.partialGamma (s : ℂ) u := by
    have hsub' :
        (∫ x in (0 : ℝ)..u, (x : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-(x : ℂ))) =
        (u : ℂ) * ∫ x in (0 : ℝ)..1,
          ((u * x : ℝ) : ℂ) ^ ((s : ℂ) - 1) * Complex.exp (-((u * x : ℝ) : ℂ)) := by
      rw [hsub, Complex.ofReal_inv, ← mul_assoc,
        mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hu_pos.ne'), one_mul]
    rw [Complex.partialGamma, ← intervalIntegral.integral_const_mul]
    simp_rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm (Complex.exp _)]
    rw [intervalIntegral.integral_const_mul, hsub', ← mul_assoc,
      ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht_pos : 0 < t := ht.1
    have hut : 0 < u * t := mul_pos hu_pos ht_pos
    have hs1 : ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) := by push_cast; ring
    have hcpow : ((u * t : ℝ) : ℂ) ^ ((s : ℂ) - 1) =
        (u : ℂ) ^ ((s : ℂ) - 1) * (t : ℂ) ^ ((s : ℂ) - 1) := by
      rw [hs1, ← Complex.ofReal_cpow hut.le, Real.mul_rpow hu_pos.le ht_pos.le,
        Complex.ofReal_mul, Complex.ofReal_cpow hu_pos.le, Complex.ofReal_cpow ht_pos.le]
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
    have hupow0 : (u : ℂ) ^ (s : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hu0)
    rw [hcpow, Complex.cpow_sub _ _ hu0, Complex.cpow_one, Complex.ofReal_mul]
    field_simp [hu0, hupow0]
  rw [hint]
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
  have hupow0 : (u : ℂ) ^ (s : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hu0)
  field_simp [hupow0]

private lemma tendstoUniformlyOn_contDiffOn_nat
    {V E : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (m : ℕ) :
    ∀ {F : ℕ → V → E} {f : V → E} {U : Set V},
      TendstoUniformlyOn F f atTop U →
      (∀ n : ℕ, ContDiffOn ℂ m (F n) U) →
      IsOpen U → ContDiffOn ℂ m f U := by
  induction m generalizing E with
  | zero =>
    intro F f U hf hF _
    simp only [Nat.cast_zero, contDiffOn_zero] at hF ⊢
    exact hf.continuousOn (Eventually.of_forall hF).frequently
  | succ m ih =>
    intro F f U hf hF hU
    simp only [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU] at hF ⊢
    have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n ↦ (hF n).1
    refine ⟨hf.differentiableOn (Eventually.of_forall hF_diff) hU, fun h ↦ by simp at h, ?_⟩
    intro x hx
    obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.mp hU x hx
    have hr : 0 < R / 2 := half_pos hR
    have hsub : ∀ z ∈ Metric.ball x (R / 2), Metric.ball z (R / 2) ⊆ U := fun z hz ↦
      (Metric.ball_subset_ball' (by linarith [Metric.mem_ball.mp hz])).trans hRU
    have hcauchy :
        UniformCauchySeqOn (fun n ↦ fderiv ℂ (F n)) atTop (Metric.ball x (R / 2)) := by
      intro u hu
      obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
      have hδ : 0 < ε * (R / 2) / 4 := by positivity
      filter_upwards [hf.uniformCauchySeqOn _ (Metric.dist_mem_uniformity hδ)] with p hp z hz
      have hd₁ :=
        (hF_diff p.1).differentiableAt (hU.mem_nhds (hsub z hz (Metric.mem_ball_self hr)))
      have hd₂ :=
        (hF_diff p.2).differentiableAt (hU.mem_nhds (hsub z hz (Metric.mem_ball_self hr)))
      have hest := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le
        (((hF_diff p.1).sub (hF_diff p.2)).mono (hsub z hz)) hr fun y hy ↦ by
          simpa [dist_eq_norm] using (hp y (hsub z hz hy)).le
      rw [fderiv_sub hd₁ hd₂] at hest
      refine hεu ?_
      rw [dist_eq_norm]
      calc ‖fderiv ℂ (F p.1) z - fderiv ℂ (F p.2) z‖ ≤ 2 * (ε * (R / 2) / 4) / (R / 2) := hest
        _ < ε := by field_simp; linarith
    choose! g' hg' using fun z (hz : z ∈ Metric.ball x (R / 2)) ↦
      cauchy_map_iff_exists_tendsto.mp (hcauchy.cauchy_map hz)
    have hT := hcauchy.tendstoUniformlyOn_of_tendsto hg'
    have hfd_eq : EqOn (fderiv ℂ f) g' (Metric.ball x (R / 2)) := by
      intro z hz
      have hhas := hasFDerivAt_of_tendstoUniformlyOnFilter
        (hT.tendstoUniformlyOnFilter.mono_right
          (le_principal_iff.mpr (Metric.isOpen_ball.mem_nhds hz)))
        (((Eventually.of_forall hF_diff).prod_mk
          (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy ↦
            hU.mem_nhds (hsub y hy (Metric.mem_ball_self hr)))).mono fun p hp ↦
          (hp.1.differentiableAt hp.2).hasFDerivAt)
        (eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun y hy ↦
          hf.tendsto_at (hsub y hy (Metric.mem_ball_self hr)))
      exact hhas.fderiv
    have hcd_g' : ContDiffOn ℂ m g' (Metric.ball x (R / 2)) := by
      refine ih (E := V →L[ℂ] E) hT (fun n ↦ ?_) Metric.isOpen_ball
      exact ((hF n).2.2).mono ((Metric.ball_subset_ball (by linarith)).trans hRU)
    exact ((hcd_g'.congr hfd_eq).contDiffAt (Metric.ball_mem_nhds x hr)).contDiffWithinAt

private lemma contDiffOn_tricomi_prod :
    ContDiffOn ℂ ∞ (fun p : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma p.1 p.2)
      ({a : ℂ | 0 < a.re} ×ˢ Set.univ) := by
  rw [contDiffOn_infty]
  intro m
  rintro ⟨a₀, w₀⟩ ⟨ha₀, _⟩
  let r : ℝ := a₀.re / 2
  have hr : 0 < r := half_pos ha₀
  let U : Set (ℂ × ℂ) := Metric.ball a₀ r ×ˢ Metric.ball w₀ 1
  have hU : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hmem : (a₀, w₀) ∈ U := ⟨Metric.mem_ball_self hr, Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall a₀ r).exists_bound_of_continuousOn
    (Complex.differentiable_one_div_Gamma.comp
      (differentiable_id.add_const 1)).continuous.continuousOn
  have hsum : Summable fun k : ℕ ↦ C * (‖w₀‖ + 1) ^ k / (k.factorial : ℝ) := by
    simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (‖w₀‖ + 1)).mul_left C
  have hunif_finset : TendstoUniformlyOn
      (fun s : Finset ℕ ↦ fun p : ℂ × ℂ ↦
        ∑ k ∈ s, (Complex.Gamma (p.1 + 1 + k))⁻¹ * p.2 ^ k)
      (fun p : ℂ × ℂ ↦ ∑' k : ℕ, (Complex.Gamma (p.1 + 1 + k))⁻¹ * p.2 ^ k) atTop U := by
    refine tendstoUniformlyOn_tsum hsum (fun k (p : ℂ × ℂ) (hp : p ∈ U) ↦ ?_)
    have ha_re : 0 < p.1.re := by
      have h1 := (Complex.abs_re_le_norm (p.1 - a₀)).trans_lt
        (by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hp.1)
      rw [Complex.sub_re, abs_lt] at h1
      dsimp only [r] at h1; dsimp only at ha₀; linarith
    have h1 : 1 ≤ (p.1 + 1).re := by rw [Complex.add_re, Complex.one_re]; linarith
    have hCa : ‖(Complex.Gamma (p.1 + 1))⁻¹‖ ≤ C := hC p.1 (Metric.ball_subset_closedBall hp.1)
    have hw : ‖p.2‖ ≤ ‖w₀‖ + 1 := by
      have hdist : ‖p.2 - w₀‖ < 1 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hp.2
      calc ‖p.2‖ = ‖(p.2 - w₀) + w₀‖ := by ring_nf
        _ ≤ ‖p.2 - w₀‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ ‖w₀‖ + 1 := by linarith
    rw [norm_mul, norm_pow, mul_comm, mul_div_assoc, ← mul_div_assoc]
    calc ‖p.2‖ ^ k * ‖(Complex.Gamma (p.1 + 1 + k))⁻¹‖
        ≤ (‖w₀‖ + 1) ^ k * (‖(Complex.Gamma (p.1 + 1))⁻¹‖ / (k.factorial : ℝ)) := by
          gcongr; exact Complex.norm_inv_Gamma_add_natCast_le h1 k
      _ ≤ (‖w₀‖ + 1) ^ k * (C / (k.factorial : ℝ)) := by gcongr
      _ = C * (‖w₀‖ + 1) ^ k / (k.factorial : ℝ) := by ring
  have hunif_nat : TendstoUniformlyOn
      (fun n : ℕ ↦ fun p : ℂ × ℂ ↦
        ∑ k ∈ Finset.range n, (Complex.Gamma (p.1 + 1 + k))⁻¹ * p.2 ^ k)
      (fun p : ℂ × ℂ ↦ ∑' k : ℕ, (Complex.Gamma (p.1 + 1 + k))⁻¹ * p.2 ^ k) atTop U :=
    fun u hu ↦ (Filter.tendsto_atTop_atTop.mpr fun s : Finset ℕ ↦
      ⟨s.sup id + 1, fun _ hn _ hk ↦
        Finset.mem_range.mpr (Nat.lt_of_le_of_lt (Finset.le_sup (f := id) hk) hn)⟩).eventually
      (hunif_finset u hu)
  have hM : ContDiffOn ℂ m
      (fun p : ℂ × ℂ ↦ ∑' k : ℕ, (Complex.Gamma (p.1 + 1 + k))⁻¹ * p.2 ^ k) U := by
    refine tendstoUniformlyOn_contDiffOn_nat (E := ℂ) m hunif_nat
      (fun n ↦ ContDiffOn.sum fun k _ ↦ ?_) hU
    have hcd :
        ContDiff ℂ ω (fun p : ℂ × ℂ ↦ (Complex.Gamma (p.1 + 1 + k))⁻¹ * p.2 ^ k) :=
      (Complex.differentiable_one_div_Gamma.contDiff.comp
        ((contDiff_fst.add contDiff_const).add contDiff_const)).mul (contDiff_snd.pow k)
    exact (hcd.of_le le_top).contDiffOn
  have heq : (fun p : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma p.1 p.2) =
      fun p : ℂ × ℂ ↦ Complex.exp (-p.2) *
        ∑' k : ℕ, (Complex.Gamma (p.1 + 1 + k))⁻¹ * p.2 ^ k := by
    ext ⟨a, w⟩
    rw [Complex.tricomiIncompleteGamma_def,
      ← (Complex.hasSum_regularizedHGFun (b := {a + 1}) (by simp) w).tsum_eq]
    simp [mul_comm]
  have hcd_all : ContDiffOn ℂ m (fun p : ℂ × ℂ ↦ Complex.tricomiIncompleteGamma p.1 p.2) U := by
    rw [heq]
    have hexp_cd : ContDiff ℂ ω (fun p : ℂ × ℂ ↦ Complex.exp (-p.2)) :=
      Complex.differentiable_exp.contDiff.comp contDiff_snd.neg
    exact ((hexp_cd.of_le le_top).contDiffOn).mul hM
  exact (hcd_all.contDiffAt (hU.mem_nhds hmem)).contDiffWithinAt

private lemma contDiffOn_regularizedUpperGamma :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ Real.regularizedUpperGamma q.1 q.2)
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} := by
  have heq : EqOn (fun q : ℝ × ℝ ↦ Real.regularizedUpperGamma q.1 q.2)
      (fun q : ℝ × ℝ ↦ 1 -
        (((q.2 ^ q.1 : ℝ) : ℂ) * Complex.tricomiIncompleteGamma (q.1 : ℂ) (q.2 : ℂ)).re)
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} := by
    rintro ⟨s, u⟩ ⟨hs, hu⟩
    dsimp only at hs hu
    change Real.regularizedUpperGamma s u =
      1 - (((u ^ s : ℝ) : ℂ) * Complex.tricomiIncompleteGamma (s : ℂ) (u : ℂ)).re
    rw [Real.regularizedUpperGamma_eq_one_sub hs, Complex.ofReal_cpow hu.le,
      ← ofReal_regularizedGamma_eq_tricomi hs hu.le, Complex.ofReal_re]
  refine ContDiffOn.congr ?_ heq
  refine contDiffOn_const.sub (Complex.reCLM.contDiff.comp_contDiffOn ?_)
  have hrpow : ContDiffOn ℝ ω (fun q : ℝ × ℝ ↦ q.2 ^ q.1)
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} := by
    have heq2 : EqOn (fun q : ℝ × ℝ ↦ q.2 ^ q.1)
        (fun q : ℝ × ℝ ↦ Real.exp (q.1 * Real.log q.2))
        {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} := by
      rintro ⟨s, u⟩ ⟨_, hu⟩; dsimp only; rw [Real.rpow_def_of_pos hu, mul_comm]
    refine ContDiffOn.congr ?_ heq2
    have hlog : ContDiffOn ℝ ω (fun q : ℝ × ℝ ↦ Real.log q.2) {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} := by
      rintro ⟨s, u⟩ ⟨_, hu⟩
      exact ((Real.contDiffAt_log.mpr hu.ne').comp (s, u)
        contDiff_snd.contDiffAt).contDiffWithinAt
    exact Real.contDiff_exp.comp_contDiffOn (contDiff_fst.contDiffOn.mul hlog)
  have hcpow : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ ((q.2 ^ q.1 : ℝ) : ℂ))
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hrpow).of_le le_top
  have htric : ContDiffOn ℝ ∞
      (fun q : ℝ × ℝ ↦ Complex.tricomiIncompleteGamma (q.1 : ℂ) (q.2 : ℂ))
      {q : ℝ × ℝ | 0 < q.1 ∧ 0 < q.2} := by
    refine (contDiffOn_tricomi_prod.restrict_scalars (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).prodMk
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)).contDiffOn ?_
    rintro ⟨s, u⟩ ⟨hs, _⟩; exact ⟨by simpa using hs, Set.mem_univ _⟩
  exact hcpow.mul htric

/-- Smoothness (`ContDiffOn ℝ ∞`) of `\widetilde{r}(x, y, z)` on the open domain
`0 < x`, `0 < y`, `0 < z`, `z ≠ 1`. -/
theorem contDiffOn_rTildeCont :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ rTildeCont p.1 p.2.1 p.2.2)
      {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≠ 1} := by
  let U : Set (ℝ × ℝ × ℝ) := {p : ℝ × ℝ × ℝ | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧ p.2.2 ≠ 1}
  have hu_cd : ContDiffOn ℝ ω (fun p : ℝ × ℝ × ℝ ↦ p.2.1 * (p.2.2 - 1) ^ 2 / (2 * p.1)) U := by
    refine (((contDiff_fst.comp contDiff_snd).mul
        (((contDiff_snd.comp contDiff_snd).sub contDiff_const).pow 2)).contDiffOn).div
      (contDiff_const.mul contDiff_fst).contDiffOn ?_
    intro p hp; have hx : 0 < p.1 := hp.1; positivity
  have hx_pow : ContDiffOn ℝ ω (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ p.2.2) U := by
    have heq : EqOn (fun p : ℝ × ℝ × ℝ ↦ p.1 ^ p.2.2)
        (fun p : ℝ × ℝ × ℝ ↦ Real.exp (p.2.2 * Real.log p.1)) U := by
      intro p hp; dsimp only; rw [Real.rpow_def_of_pos hp.1, mul_comm]
    refine ContDiffOn.congr ?_ heq
    have hlog : ContDiffOn ℝ ω (fun p : ℝ × ℝ × ℝ ↦ Real.log p.1) U := fun p hp ↦
      ((Real.contDiffAt_log.mpr hp.1.ne').comp p contDiff_fst.contDiffAt).contDiffWithinAt
    exact Real.contDiff_exp.comp_contDiffOn ((contDiff_snd.comp contDiff_snd).contDiffOn.mul hlog)
  have hexp_u : ContDiffOn ℝ ω
      (fun p : ℝ × ℝ × ℝ ↦ Real.exp (p.2.1 * (p.2.2 - 1) ^ 2 / (2 * p.1))) U :=
    Real.contDiff_exp.comp_contDiffOn hu_cd
  have hQ : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ × ℝ ↦
        Real.regularizedUpperGamma p.2.2 (p.2.1 * (p.2.2 - 1) ^ 2 / (2 * p.1))) U := by
    refine contDiffOn_regularizedUpperGamma.comp
      ((contDiff_snd.comp contDiff_snd).contDiffOn.prodMk (hu_cd.of_le le_top)) ?_
    intro p hp; rcases hp with ⟨hx, hy, hz, hz1⟩
    have hsub : (p.2.2 - 1) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr hz1)
    exact ⟨hz, by positivity⟩
  simpa only [rTildeCont_def] using
    ((hx_pow.mul hexp_u).of_le le_top).mul hQ

/-- First infinite series formula in Theorem `\label{2012a}` for `0 < x`, `0 ≤ y`, `0 < z`
(including the `(y (z - 1)^2 / (2x))^z` factor multiplying `(Γ(z))⁻¹`). -/
theorem rTildeCont_eq_tsum_one {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 < z) :
    rTildeCont x y z =
      x ^ z * Real.exp (y * (z - 1) ^ 2 / (2 * x)) *
        (1 - (Real.Gamma z)⁻¹ * (y * (z - 1) ^ 2 / (2 * x)) ^ z *
          ∑' k : ℕ, (-1 : ℝ) ^ k * y ^ k * (z - 1) ^ (2 * k) /
            ((2 : ℝ) ^ k * (k.factorial : ℝ) * x ^ k * (z + (k : ℝ)))) := by
  set u : ℝ := y * (z - 1) ^ 2 / (2 * x)
  have hu : 0 ≤ u := by positivity
  have hne : ∀ k : ℕ, (z : ℂ) ≠ -(k : ℂ) := fun k h ↦ by
    have := congr_arg Complex.re h; simp at this; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hre := (Complex.reCLM.hasSum
    (Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast hne (u : ℂ))).tsum_eq
  have hreg : TauCeti.regularizedGamma z u =
      (Real.Gamma z)⁻¹ * u ^ z *
        ∑' k : ℕ, (-1 : ℝ) ^ k * y ^ k * (z - 1) ^ (2 * k) /
          ((2 : ℝ) ^ k * (k.factorial : ℝ) * x ^ k * (z + (k : ℝ))) := by
    rw [show TauCeti.regularizedGamma z u =
        ((u : ℂ) ^ (z : ℂ) * Complex.tricomiIncompleteGamma (z : ℂ) (u : ℂ)).re by
          rw [← ofReal_regularizedGamma_eq_tricomi hz hu, Complex.ofReal_re],
      ← Complex.ofReal_cpow hu, Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← hre]
    have hterm :
        (fun k : ℕ ↦ Complex.reCLM
          ((Complex.Gamma (z : ℂ))⁻¹ * ((-(u : ℂ)) ^ k / ((k.factorial : ℂ) * ((z : ℂ) + k))))) =
        fun k : ℕ ↦ (Real.Gamma z)⁻¹ *
          ((-1 : ℝ) ^ k * y ^ k * (z - 1) ^ (2 * k) /
            ((2 : ℝ) ^ k * (k.factorial : ℝ) * x ^ k * (z + (k : ℝ)))) := by
      ext k
      rw [show (Complex.Gamma (z : ℂ))⁻¹ * ((-(u : ℂ)) ^ k / ((k.factorial : ℂ) * ((z : ℂ) + k))) =
            (((Real.Gamma z)⁻¹ * ((-u) ^ k / ((k.factorial : ℝ) * (z + (k : ℝ)))) : ℝ) : ℂ) by
          simp [Complex.Gamma_ofReal], Complex.reCLM_apply, Complex.ofReal_re]
      congr 1; dsimp only [u]
      rw [neg_eq_neg_one_mul, mul_pow, div_pow, mul_pow, mul_pow, ← pow_mul]
      field_simp [hx.ne']
    rw [hterm, tsum_mul_left]; ring
  rw [rTildeCont_def, Real.regularizedUpperGamma_eq_one_sub hz, hreg]

/-- Second infinite series formula in Theorem `\label{2012a}` for `0 < x`, `0 ≤ y`, `0 < z`. -/
theorem rTildeCont_eq_tsum_two {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 < z) :
    rTildeCont x y z =
      x ^ z * Real.exp ((z - 1) ^ 2 * y / (2 * x)) -
        (y ^ z * ((z - 1) ^ 2) ^ z / (2 : ℝ) ^ z) *
          ∑' k : ℕ, y ^ k * (z - 1) ^ (2 * k) /
            ((2 : ℝ) ^ k * x ^ k * Real.Gamma (z + (k : ℝ) + 1)) := by
  set u : ℝ := y * (z - 1) ^ 2 / (2 * x)
  have hu : 0 ≤ u := by positivity
  have hre := (Complex.reCLM.hasSum
    (Complex.hasSum_tricomiIncompleteGamma (z : ℂ) (u : ℂ))).tsum_eq
  have hreg : TauCeti.regularizedGamma z u =
      u ^ z * Real.exp (-u) *
        ∑' k : ℕ, y ^ k * (z - 1) ^ (2 * k) /
          ((2 : ℝ) ^ k * x ^ k * Real.Gamma (z + (k : ℝ) + 1)) := by
    rw [show TauCeti.regularizedGamma z u =
        ((u : ℂ) ^ (z : ℂ) * Complex.tricomiIncompleteGamma (z : ℂ) (u : ℂ)).re by
          rw [← ofReal_regularizedGamma_eq_tricomi hz hu, Complex.ofReal_re],
      ← Complex.ofReal_cpow hu, Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← hre]
    have hterm :
        (fun k : ℕ ↦ Complex.reCLM
          (Complex.exp (-(u : ℂ)) * (u : ℂ) ^ k / Complex.Gamma ((z : ℂ) + k + 1))) =
        fun k : ℕ ↦ Real.exp (-u) *
          (y ^ k * (z - 1) ^ (2 * k) / ((2 : ℝ) ^ k * x ^ k * Real.Gamma (z + (k : ℝ) + 1))) := by
      ext k
      have hG : Complex.Gamma ((z : ℂ) + k + 1) = ((Real.Gamma (z + (k : ℝ) + 1) : ℝ) : ℂ) := by
        have : (z : ℂ) + (k : ℂ) + 1 = ((z + (k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.Gamma_ofReal]
      rw [show Complex.exp (-(u : ℂ)) * (u : ℂ) ^ k / Complex.Gamma ((z : ℂ) + k + 1) =
            ((Real.exp (-u) * (u ^ k / Real.Gamma (z + (k : ℝ) + 1)) : ℝ) : ℂ) by
          rw [hG]; simp; ring,
        Complex.reCLM_apply, Complex.ofReal_re]
      congr 1; dsimp only [u]
      rw [div_pow, mul_pow, mul_pow, ← pow_mul]; field_simp [hx.ne']
    rw [hterm, tsum_mul_left]; ring
  have hpref : x ^ z * (y * (z - 1) ^ 2 / (2 * x)) ^ z =
      y ^ z * ((z - 1) ^ 2) ^ z / (2 : ℝ) ^ z := by
    rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hy (sq_nonneg _), Real.mul_rpow zero_le_two hx.le]
    field_simp [(Real.rpow_pos_of_pos hx z).ne']
  have hu_comm : y * (z - 1) ^ 2 / (2 * x) = (z - 1) ^ 2 * y / (2 * x) := by ring
  have hmerge : x ^ z * Real.exp ((z - 1) ^ 2 * y / (2 * x)) *
      (u ^ z * Real.exp (-u) * ∑' k : ℕ, y ^ k * (z - 1) ^ (2 * k) /
        ((2 : ℝ) ^ k * x ^ k * Real.Gamma (z + (k : ℝ) + 1))) =
      (x ^ z * u ^ z) * (Real.exp ((z - 1) ^ 2 * y / (2 * x)) * Real.exp (-u)) *
        ∑' k : ℕ, y ^ k * (z - 1) ^ (2 * k) /
          ((2 : ℝ) ^ k * x ^ k * Real.Gamma (z + (k : ℝ) + 1)) := by ring
  rw [rTildeCont_def, Real.regularizedUpperGamma_eq_one_sub hz, hreg, hu_comm, mul_sub, mul_one,
    hmerge, ← Real.exp_add,
    show (z - 1) ^ 2 * y / (2 * x) + -u = 0 by dsimp only [u]; rw [hu_comm]; ring,
    Real.exp_zero, mul_one, ← hu_comm, hpref]

/-- Specialization `\widetilde{r}(1, 1, z)` (Example `\label{1812c}`(a)). -/
theorem rTildeCont_one_one_tsum_one {z : ℝ} (hz : 0 < z) :
    rTildeCont 1 1 z =
      Real.exp ((z - 1) ^ 2 / 2) *
        (1 - (Real.Gamma z)⁻¹ * ((z - 1) ^ 2 / 2) ^ z *
          ∑' k : ℕ, (-1 : ℝ) ^ k * (z - 1) ^ (2 * k) /
            ((2 : ℝ) ^ k * (k.factorial : ℝ) * (z + (k : ℝ)))) := by
  rw [rTildeCont_eq_tsum_one zero_lt_one zero_le_one hz]; simp

/-- Specialization `\widetilde{r}(1, 1, z)` (Example `\label{1812c}`(b)). -/
theorem rTildeCont_one_one_tsum_two {z : ℝ} (hz : 0 < z) :
    rTildeCont 1 1 z =
      Real.exp ((z - 1) ^ 2 / 2) -
        ((z - 1) ^ 2) ^ z *
          ∑' k : ℕ, (z - 1) ^ (2 * k) /
            ((2 : ℝ) ^ (z + (k : ℝ)) * Real.Gamma (z + (k : ℝ) + 1)) := by
  rw [rTildeCont_eq_tsum_two zero_lt_one zero_le_one hz]
  simp only [Real.one_rpow, one_mul, mul_one, one_pow, div_eq_mul_inv]
  have h2z : (2 : ℝ) ^ z ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two z).ne'
  have hterm :
      (fun k : ℕ ↦ (z - 1) ^ (2 * k) * ((2 : ℝ) ^ k * Real.Gamma (z + (k : ℝ) + 1))⁻¹) =
      fun k : ℕ ↦ (2 : ℝ) ^ z *
        ((z - 1) ^ (2 * k) * ((2 : ℝ) ^ (z + (k : ℝ)) * Real.Gamma (z + (k : ℝ) + 1))⁻¹) := by
    ext k; rw [Real.rpow_add zero_lt_two, Real.rpow_natCast]; field_simp [h2z]
  rw [hterm, tsum_mul_left]; field_simp [h2z]

/-- Specialization `\widetilde{r}(x, 2x(z-1)^{-2}, z)` (Example `\label{1812c}`(c)). -/
theorem rTildeCont_x_two_mul_x_inv_sq {x z : ℝ} (hx : 0 < x) (hz : 0 < z) (hz1 : z ≠ 1) :
    rTildeCont x (2 * x * ((z - 1) ^ 2)⁻¹) z =
      Real.exp 1 * x ^ z - x ^ z * ∑' k : ℕ, 1 / Real.Gamma (z + (k : ℝ) + 1) := by
  have hsq : (z - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hz1)
  rw [rTildeCont_eq_tsum_two hx (by positivity) hz,
    show (z - 1) ^ 2 * (2 * x * ((z - 1) ^ 2)⁻¹) / (2 * x) = 1 by field_simp [hx.ne', hsq],
    ← Real.mul_rpow (by positivity) (sq_nonneg _),
    show 2 * x * ((z - 1) ^ 2)⁻¹ * (z - 1) ^ 2 = 2 * x by field_simp [hsq],
    Real.mul_rpow zero_le_two hx.le,
    mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos zero_lt_two z).ne']
  have hterm :
      (fun k : ℕ ↦ (2 * x * ((z - 1) ^ 2)⁻¹) ^ k * (z - 1) ^ (2 * k) /
        ((2 : ℝ) ^ k * x ^ k * Real.Gamma (z + (k : ℝ) + 1))) =
      fun k : ℕ ↦ 1 / Real.Gamma (z + (k : ℝ) + 1) := by
    ext k; rw [mul_pow, mul_pow, inv_pow, ← pow_mul]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hxk : x ^ k ≠ 0 := pow_ne_zero k hx.ne'
    have hsqk : ((z - 1) ^ 2) ^ k ≠ 0 := pow_ne_zero k hsq
    field_simp [h2k, hxk, hsqk]
  rw [hterm]; ring

/-- Homogeneity `\widetilde{r}(x, y, z) = y^z \widetilde{r}(x / y, 1, z)` for `0 < x`, `0 < y`,
`0 < z` (Example `\label{1812c}`(d)). -/
theorem rTildeCont_homog_y {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    rTildeCont x y z = y ^ z * rTildeCont (x / y) 1 z := by
  let _ := hz
  have harg : 1 * (z - 1) ^ 2 / (2 * (x / y)) = y * (z - 1) ^ 2 / (2 * x) := by
    field_simp [hx.ne', hy.ne']
  rw [rTildeCont_def, rTildeCont_def, harg, Real.div_rpow hx.le hy.le]
  field_simp [(Real.rpow_pos_of_pos hy z).ne']

/-- Upper bound `\widetilde{r}(x, y, z) \le x^z e^{y(z-1)^2/(2x)}` for `0 < x`, `0 ≤ y`, `0 < z`
(Example `\label{1812c}`(e)). -/
theorem rTildeCont_le_rpow_mul_exp {x y z : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hz : 0 < z) :
    rTildeCont x y z ≤ x ^ z * Real.exp (y * (z - 1) ^ 2 / (2 * x)) := by
  let _ := hy; let _ := hz; rw [rTildeCont_def]
  exact mul_le_of_le_one_right (by positivity) (Real.regularizedUpperGamma_le_one z _)

/-- Counterexample showing that omitting the factor `(y (z - 1)^2 / (2x))^z` in the first series
of Theorem `\label{2012a}` fails at `x = 1`, `y = 1`, `z = 2` (`rTildeCont 1 1 2 = 3 / 2`, while
the unscaled expression is bounded above by `4 / 3`). -/
theorem thm_2012a_unscaled_counterexample :
    let x : ℝ := 1
    let y : ℝ := 1
    let z : ℝ := 2
    rTildeCont x y z ≠
      x ^ z * Real.exp (y * (z - 1) ^ 2 / (2 * x)) *
        (1 - (Real.Gamma z)⁻¹ *
          ∑' k : ℕ, (-1 : ℝ) ^ k * y ^ k * (z - 1) ^ (2 * k) /
            ((2 : ℝ) ^ k * (k.factorial : ℝ) * x ^ k * (z + (k : ℝ)))) := by
  intro x y z
  have hlhs : rTildeCont x y z = 3 / 2 := by
    dsimp only [x, y, z]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      rTildeCont_natCast (by norm_num) (by norm_num) (by norm_num : 1 ≤ 2),
      rTilde_eq_mul_truncExp 1 1 (by norm_num) one_ne_zero, truncExp_def,
      Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  let b : ℕ → ℝ := fun k ↦ 1 / ((2 : ℝ) ^ k * (k.factorial : ℝ) * ((k : ℝ) + 2))
  let a : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * b k
  have hb_pos (k : ℕ) : 0 < b k := by dsimp only [b]; positivity
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun k ↦ by
    dsimp only [b]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)
    have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ k))
    have hlin : ((k : ℝ) + 2) ≤ (((k + 1 : ℕ) : ℝ) + 2) := by push_cast; linarith
    gcongr
  have hb_sum : Summable b := by
    refine Summable.of_nonneg_of_le (fun k ↦ (hb_pos k).le) (fun k ↦ ?_)
      (summable_geometric_two : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k)
    dsimp only [b]
    rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
    have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
    have hlin : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ k * 1 * 1 := by ring
      _ ≤ (2 : ℝ) ^ k * (k.factorial : ℝ) * ((k : ℝ) + 2) := by gcongr
  have ha_sum : Summable a := by
    refine Summable.of_norm_bounded (g := b) hb_sum fun k ↦ ?_
    dsimp only [a]; rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (hb_pos k).le]
  have ha_eq :
      (∑' k : ℕ, (-1 : ℝ) ^ k * y ^ k * (z - 1) ^ (2 * k) /
        ((2 : ℝ) ^ k * (k.factorial : ℝ) * x ^ k * (z + (k : ℝ)))) = ∑' k : ℕ, a k := by
    refine tsum_congr fun k ↦ ?_
    dsimp only [a, b, x, y, z]
    simp only [one_pow, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
      show (2 : ℝ) + (k : ℝ) = (k : ℝ) + 2 by ring, div_eq_mul_inv, one_mul]
  have htail_nn : 0 ≤ ∑' m : ℕ, a (m + 2) := by
    have hshift : Summable fun m : ℕ ↦ a (m + 2) := (summable_nat_add_iff 2).mpr ha_sum
    have halt : ∀ (f : ℕ → ℝ), Antitone f → (∀ n, 0 ≤ f n) →
        ∀ N : ℕ, 0 ≤ ∑ m ∈ Finset.range N, (-1 : ℝ) ^ m * f m := by
      intro f hf hf0 N
      induction N using Nat.strong_induction_on generalizing f with
      | ind N ih =>
        rcases N with _ | _ | N
        · simp only [Finset.range_zero, Finset.sum_empty, le_refl]
        · simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul]
          exact hf0 0
        · rw [Finset.sum_range_succ', Finset.sum_range_succ']
          have h01 : 0 ≤ (-1 : ℝ) ^ 1 * f 1 + (-1 : ℝ) ^ 0 * f 0 := by
            simp only [pow_one, neg_mul, one_mul, pow_zero]; linarith [hf (Nat.zero_le 1)]
          have hrest :
              (∑ x ∈ Finset.range N, (-1 : ℝ) ^ (x + 1 + 1) * f (x + 1 + 1)) =
                ∑ x ∈ Finset.range N, (-1 : ℝ) ^ x * f (x + 2) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [show x + 1 + 1 = x + 2 by omega, pow_add]; ring
          rw [hrest, zero_add]
          have hih := ih N (by omega) (fun x ↦ f (x + 2))
            (fun x y hxy ↦ hf (by omega)) (fun x ↦ hf0 (x + 2))
          linarith
    have hrewrite : (fun m : ℕ ↦ a (m + 2)) = fun m : ℕ ↦ (-1 : ℝ) ^ m * b (m + 2) := by
      ext m
      dsimp only [a]
      rw [pow_add]; ring
    rw [hrewrite]
    exact ge_of_tendsto' (hrewrite ▸ hshift).hasSum.tendsto_sum_nat
      (halt (fun m ↦ b (m + 2)) (fun x y hxy ↦ hb_anti (by omega)) fun m ↦ (hb_pos (m + 2)).le)
  have ha_ge : (1 : ℝ) / 3 ≤ ∑' k : ℕ, a k := by
    rw [ha_sum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr ha_sum).tsum_eq_zero_add]
    have ha0 : a 0 = 1 / 2 := by dsimp [a, b]; norm_num
    have ha1 : a 1 = -(1 / 6) := by dsimp [a, b]; norm_num
    linarith
  have hexp_lt : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [hlhs, ha_eq]
  have hgam : Real.Gamma z = 1 := by
    dsimp only [z]; rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    simp
  have hrhs_lt :
      x ^ z * Real.exp (y * (z - 1) ^ 2 / (2 * x)) * (1 - (Real.Gamma z)⁻¹ * ∑' k : ℕ, a k) <
        3 / 2 := by
    rw [hgam]
    have hfac1 : x ^ z * Real.exp (y * (z - 1) ^ 2 / (2 * x)) = Real.exp (1 / 2 : ℝ) := by
      dsimp only [x, y, z]; norm_num
    rw [hfac1]
    have h1 : 1 - (1 : ℝ)⁻¹ * ∑' k : ℕ, a k ≤ 2 / 3 := by linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  linarith

end Papers.arxiv_2401_10004

end
