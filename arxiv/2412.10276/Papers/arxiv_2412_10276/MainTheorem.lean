module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze,
   "Quantified Cramér-Wold Continuity Theorem for the Kantorovich Transport Distance",
   arXiv:2412.10276, https://arxiv.org/abs/2412.10276. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10276.FourierSmoothing

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Quantified Cramér–Wold Continuity Theorem (Sections 1 and 5)

Formalization of the parameter optimization in Section 5 and the main theorem and corollaries
in Section 1 of Bobkov and Götze, *Quantified Cramér–Wold Continuity Theorem for the Kantorovich
Transport Distance* (`arXiv:2412.10276`):

- Parameter optimization over $(r, \varepsilon)$ and scale normalization (Equations (5.4)–(5.5)).
- **Theorem 1.1** (`cramerWold_wassersteinEDist_le`, Equations (1.4)–(1.5)):
  for probability measures $\mu, \nu$ on $\mathbb{R}^d$ with $(\int \|x\|^p \, d\mu)^{1/p} \le b$
  and $(\int \|y\|^p \, d\nu)^{1/p} \le b$ ($p > 1$, $b \ge 0$),
  $$W_1(\mu, \nu) \le 18 \, b^{1 - \alpha} \sup_{\|\theta\| = 1}
    W_1(\langle \cdot, \theta \rangle_\# \mu, \langle \cdot, \theta \rangle_\# \nu)^\alpha,$$
  where $\alpha = \frac{2}{d p^* + 2}$ and $p^* = \frac{p}{p - 1}$.
- **Equation (1.6)** (`cramerWold_wassersteinEDist_le_of_supported_unitBall`): bounded-support
  limit $p \to \infty$ for measures supported on the unit ball $B_1$.
- **$L^2$ isotropic corollary** (`cramerWold_wassersteinEDist_le_of_secondMoment_le_dim`):
  specialization to $p = 2$, $b = \sqrt{d}$.

## Main declarations

- `Papers.arxiv_2412_10276.cramerWold_wassersteinEDist_le`
- `Papers.arxiv_2412_10276.cramerWold_wassersteinEDist_le_of_supported_unitBall`
- `Papers.arxiv_2412_10276.cramerWold_wassersteinEDist_le_of_secondMoment_le_dim`

## Source correspondence

- `Cramer-Wold9-update.tex`:
  - Section 1, Theorem 1.1 (Equations (1.4)–(1.5)), Equation (1.6), and $L^2$ corollary.
  - Section 5, Equations (5.4)–(5.5) and Proof of Theorem 1.1.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Metric
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2412_10276

/-! ### 1. Parameter Optimization and Theorem 1.1 (Equations (1.4)–(1.5) and (5.4)–(5.5)) -/

section MainTheorem

private lemma integral_norm_le_one_of_rpow_le_one {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {p : ℝ} (hp : 1 < p)
    (hintp : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hmom : ∫ x, ‖x‖ ^ p ∂μ ≤ 1) :
    ∫ x, ‖x‖ ∂μ ≤ 1 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let q : ℝ := cramerWoldConjugate p
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp, ?_⟩
    dsimp only [q]; rw [cramerWoldConjugate_def]; field_simp [(sub_pos.2 hp).ne']; ring
  have hnorm_int : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ :=
    (hasFiniteMoment_one_of_rpow_le hp hintp).integrable_of_lipschitzWith
      (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
        rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact abs_norm_sub_norm_le x y)
  calc ∫ x, ‖x‖ ∂μ ≤ ∫ x, (‖x‖ ^ p / p + 1 / q) ∂μ :=
        integral_mono hnorm_int ((hintp.div_const p).add (integrable_const (1 / q))) fun x ↦ by
          simpa [abs_of_nonneg (norm_nonneg x), Real.one_rpow] using Real.young_inequality ‖x‖ 1 hpq
    _ = (∫ x, ‖x‖ ^ p ∂μ) / p + 1 / q := by
        rw [integral_add (hintp.div_const p) (integrable_const (1 / q)), integral_div]; simp
    _ ≤ 1 / p + 1 / q := by gcongr
    _ = 1 := inv_add_inv_cramerWoldConjugate hp0.ne'

private lemma wassersteinEDist_toReal_le_two_of_unit_moment {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 < p)
    (hintμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hintν : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ν)
    (hmomμ : ∫ x, ‖x‖ ^ p ∂μ ≤ 1)
    (hmomν : ∫ x, ‖x‖ ^ p ∂ν ≤ 1) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤ 2 := by
  have hfmμ := hasFiniteMoment_one_of_rpow_le hp hintμ
  have hfmν := hasFiniteMoment_one_of_rpow_le hp hintν
  rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hfmμ hfmν 0]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_two
    (iSup₂_le fun u huLip ↦ iSup_le fun hu0 ↦ ENNReal.ofReal_le_ofReal ?_)
  have hbound : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
      TauCeti.HasFiniteMoment 1 ρ →
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ρ →
      ∫ x, ‖x‖ ^ p ∂ρ ≤ 1 → |∫ x, u x ∂ρ| ≤ 1 := by
    intro ρ _ hfmρ hintρ hmomρ
    have hnormρ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ρ :=
      hfmρ.integrable_of_lipschitzWith
        (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
          rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]; exact abs_norm_sub_norm_le x y)
    refine abs_integral_le_integral_abs.trans ((integral_mono
      (hfmρ.integrable_of_lipschitzWith huLip).abs hnormρ fun x ↦ by
        simpa [Real.dist_eq, hu0, dist_zero_right] using huLip.dist_le_mul x 0).trans
      (integral_norm_le_one_of_rpow_le_one hp hintρ hmomρ))
  have h1 := abs_le.1 (hbound μ hfmμ hintμ hmomμ)
  have h2 := abs_le.1 (hbound ν hfmν hintν hmomν)
  linarith

private lemma cramerWold_wassersteinEDist_le_unit {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p : ℝ} (hp : 1 < p)
    (hintμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hintν : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ν)
    (hmomμ : ∫ x, ‖x‖ ^ p ∂μ ≤ 1)
    (hmomν : ∫ x, ‖x‖ ^ p ∂ν ≤ 1) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      18 * (unitSphereMaxSlicedW1 μ ν) ^ (cramerWoldAlpha d p) := by
  have hp1 : 0 < p - 1 := sub_pos.2 hp
  have hfmμ := hasFiniteMoment_one_of_rpow_le hp hintμ
  have hfmν := hasFiniteMoment_one_of_rpow_le hp hintν
  have hcombined : ∀ {ε r : ℝ}, 0 < ε → 0 < r →
      (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
        6 * unitSphereMaxSlicedW1 μ ν * (r / ε) ^ ((d : ℝ) / 2) +
          4 * (1 + ε) * (2 * (1 + ε) / r) ^ (p - 1) + 2 * ε := by
    intro ε r hε hr
    have h52 := wassersteinEDist_toReal_le_truncatedWassersteinW1_ballSmoothedMeasure
      hp zero_le_one hε.le hr hintμ hintν
      (by simpa [Real.one_rpow] using hmomμ) (by simpa [Real.one_rpow] using hmomν)
    have h53 := truncatedWassersteinW1_ballSmoothedMeasure_le hε hr hfmμ hfmν
    linarith
  set M : ℝ := unitSphereMaxSlicedW1 μ ν
  have hM_nn : 0 ≤ M := unitSphereMaxSlicedW1_nonneg μ ν
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · rw [← hM0, Real.zero_rpow (cramerWoldAlpha_pos d hp).ne', mul_zero]
    have hε_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hbase_lim : Tendsto (fun n : ℕ ↦
        2 * (1 + (1 / ((n : ℝ) + 1))) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      convert ((hε_lim.const_add 1).const_mul 2).mul hε_lim using 1
      · ext n; ring
      · ring
    have hrpow_lim : Tendsto (fun n : ℕ ↦
        (2 * (1 + (1 / ((n : ℝ) + 1))) / ((n : ℝ) + 1)) ^ (p - 1)) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using hbase_lim.rpow_const (Or.inr hp1.le)
    have hlim : Tendsto (fun n : ℕ ↦
        4 * (1 + (1 / ((n : ℝ) + 1))) *
          (2 * (1 + (1 / ((n : ℝ) + 1))) / ((n : ℝ) + 1)) ^ (p - 1) +
        2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (((hε_lim.const_add 1).const_mul 4).mul hrpow_lim).add (hε_lim.const_mul 2)
    refine ge_of_tendsto' hlim fun n : ℕ ↦ by
      simpa [M, ← hM0] using hcombined (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
        (by positivity : (0 : ℝ) < (n : ℝ) + 1)
  · let E : ℝ := (p - 1) + (d : ℝ) / 2
    have hE : 0 < E := by positivity
    let beta : ℝ := ((p - 1) * ((d : ℝ) / 2)) / E
    have hbeta_nn : 0 ≤ beta := by positivity
    have hbeta1 : 0 < beta + 1 := by linarith
    let A : ℝ := M ^ ((p - 1) / E)
    have hA_pos : 0 < A := Real.rpow_pos_of_pos hMpos _
    have hA_alpha : A ^ (1 / (beta + 1)) = M ^ (cramerWoldAlpha d p) := by
      dsimp only [A]; rw [← Real.rpow_mul hM_nn]; congr 1
      exact cramerWoldAlpha_exponent_identity d hp
    by_cases hsmall : A ^ (1 / (beta + 1)) ≤ 1 / 6
    · let delta : ℝ := A ^ (1 / (beta + 1))
      have hdelta_pos : 0 < delta := Real.rpow_pos_of_pos hA_pos _
      let c : ℝ := 3
      let ε : ℝ := c * delta
      let s : ℝ := (M⁻¹ * delta ^ ((d : ℝ) / 2)) ^ (1 / E)
      have hs_pos : 0 < s := Real.rpow_pos_of_pos (by positivity) _
      let r : ℝ := c * s
      have h2ε : 2 * (1 + ε) ≤ c := by dsimp only [ε, c] at *; linarith
      have hstep1 : (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
          6 * M * (s / delta) ^ ((d : ℝ) / 2) + 2 * c * (s⁻¹) ^ (p - 1) + 2 * c * delta := by
        have h := hcombined (by positivity : 0 < ε) (by positivity : 0 < r)
        have hrε : r / ε = s / delta := by dsimp only [r, ε, c]; field_simp
        have hcr : 2 * (1 + ε) / r ≤ s⁻¹ :=
          (div_le_div_of_nonneg_right h2ε (by positivity)).trans_eq
            (by dsimp only [r, c]; field_simp)
        have hpow_le : (2 * (1 + ε) / r) ^ (p - 1) ≤ (s⁻¹) ^ (p - 1) :=
          Real.rpow_le_rpow (by positivity) hcr hp1.le
        have hterm2 : 4 * (1 + ε) * (2 * (1 + ε) / r) ^ (p - 1) ≤ 2 * c * (s⁻¹) ^ (p - 1) := by
          calc 4 * (1 + ε) * (2 * (1 + ε) / r) ^ (p - 1)
              = (2 * (2 * (1 + ε))) * (2 * (1 + ε) / r) ^ (p - 1) := by ring
            _ ≤ (2 * c) * (s⁻¹) ^ (p - 1) := by gcongr
        have h2cε : 2 * ε = 2 * c * delta := by dsimp only [ε]; ring
        rw [hrε, h2cε] at h; linarith
      have hterm_s1 : M * (s / delta) ^ ((d : ℝ) / 2) = A * delta ^ (-beta) := by
        have hs_expand : s = M ^ (-1 / E) * delta ^ (((d : ℝ) / 2) / E) := by
          dsimp only [s]
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_neg_one,
            ← Real.rpow_mul hM_nn, ← Real.rpow_mul hdelta_pos.le]
          congr 2 <;> ring
        have hs_div : s / delta = M ^ (-1 / E) * delta ^ (((d : ℝ) / 2) / E - 1) := by
          rw [hs_expand, mul_div_assoc]; congr 1; rw [Real.rpow_sub hdelta_pos, Real.rpow_one]
        rw [hs_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM_nn,
          ← Real.rpow_mul hdelta_pos.le, ← mul_assoc,
          ← Real.rpow_one_add' hM_nn (by
            have : 1 + (-1 / E) * ((d : ℝ) / 2) = (p - 1) / E := by
              dsimp only [E]; field_simp [hE.ne']; ring
            rw [this]; positivity)]
        dsimp only [A, beta]; congr 1
        · congr 1; dsimp only [E]; field_simp [hE.ne']; ring
        · congr 1; dsimp only [E]; field_simp [hE.ne']; ring
      have hterm_s2 : (s⁻¹) ^ (p - 1) = A * delta ^ (-beta) := by
        have hs_inv : s⁻¹ = M ^ (1 / E) * delta ^ (-(((d : ℝ) / 2) / E)) := by
          dsimp only [s]
          rw [← Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_neg_one, ← Real.rpow_mul hM_nn, ← Real.rpow_mul hdelta_pos.le]
          congr 2 <;> ring
        rw [hs_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hM_nn,
          ← Real.rpow_mul hdelta_pos.le]
        dsimp only [A, beta]; congr 1 <;> (congr 1; ring)
      have hAdelta : A * delta ^ (-beta) = delta := by
        have hA_eq : A = delta ^ (beta + 1) := by
          dsimp only [delta]
          rw [← Real.rpow_mul hA_pos.le, one_div_mul_cancel hbeta1.ne', Real.rpow_one]
        rw [hA_eq, ← Real.rpow_add hdelta_pos]; simp
      rw [mul_assoc 6, hterm_s1, hterm_s2, hAdelta] at hstep1
      rw [← hA_alpha]; dsimp only [c, delta] at hstep1 ⊢; linarith
    · push Not at hsmall
      have h2 := wassersteinEDist_toReal_le_two_of_unit_moment hp hintμ hintν hmomμ hmomν
      rw [← hA_alpha]; linarith

private lemma wassersteinEDist_toReal_map_bijective_lip
    {α β : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
    [PseudoEMetricSpace β] [MeasurableSpace β]
    (hedistα : Measurable (Function.uncurry (edist : α → α → ℝ≥0∞)))
    (hedistβ : Measurable (Function.uncurry (edist : β → β → ℝ≥0∞)))
    {f : α → β} {g : β → α} {c : ℝ} (hc : 0 < c)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_lip : LipschitzWith (Real.toNNReal c) f)
    (hg_lip : LipschitzWith (Real.toNNReal c⁻¹) g)
    (hinv : g ∘ f = id)
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (TauCeti.wassersteinEDist 1 (μ.map f) (ν.map f)).toReal =
      c * (TauCeti.wassersteinEDist 1 μ ν).toReal := by
  have h1 : TauCeti.wassersteinEDist 1 (μ.map f) (ν.map f) ≤
      ENNReal.ofReal c * TauCeti.wassersteinEDist 1 μ ν :=
    (TauCeti.wassersteinEDist_map_le_mul hedistβ hf_meas hf_lip μ ν).trans_eq
      (by rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal c hc.le])
  have h2 : TauCeti.wassersteinEDist 1 μ ν ≤
      ENNReal.ofReal c⁻¹ * TauCeti.wassersteinEDist 1 (μ.map f) (ν.map f) := by
    have hback : ∀ ρ : Measure α, (ρ.map f).map g = ρ := fun ρ ↦ by
      rw [Measure.map_map hg_meas hf_meas, hinv, Measure.map_id]
    calc TauCeti.wassersteinEDist 1 μ ν
        = TauCeti.wassersteinEDist 1 ((μ.map f).map g) ((ν.map f).map g) := by
          rw [hback μ, hback ν]
      _ ≤ (Real.toNNReal c⁻¹ : ℝ≥0∞) * TauCeti.wassersteinEDist 1 (μ.map f) (ν.map f) :=
          TauCeti.wassersteinEDist_map_le_mul hedistα hg_meas hg_lip _ _
      _ = ENNReal.ofReal c⁻¹ * TauCeti.wassersteinEDist 1 (μ.map f) (ν.map f) := by
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal c⁻¹ (inv_nonneg.2 hc.le)]
  by_cases hfin : TauCeti.wassersteinEDist 1 μ ν = ∞
  · have hmul_top : ENNReal.ofReal c⁻¹ * TauCeti.wassersteinEDist 1 (μ.map f) (ν.map f) = ∞ :=
      top_le_iff.1 (hfin ▸ h2)
    have hfin_f : TauCeti.wassersteinEDist 1 (μ.map f) (ν.map f) = ∞ := by
      rcases ENNReal.mul_eq_top.1 hmul_top with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · exact absurd h ENNReal.ofReal_ne_top
    simp [hfin, hfin_f]
  · have hfin_f : TauCeti.wassersteinEDist 1 (μ.map f) (ν.map f) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
    have h1r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h1r
    have h2r := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_f) h2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hc.le)] at h2r
    refine le_antisymm h1r ?_
    calc c * (TauCeti.wassersteinEDist 1 μ ν).toReal
        ≤ c * (c⁻¹ * (TauCeti.wassersteinEDist 1 (μ.map f) (ν.map f)).toReal) := by gcongr
      _ = (TauCeti.wassersteinEDist 1 (μ.map f) (ν.map f)).toReal := by
          rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

private lemma wassersteinEDist_toReal_map_smul {d : ℕ} {c : ℝ} (hc : 0 < c)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (TauCeti.wassersteinEDist 1 (μ.map (c • ·)) (ν.map (c • ·))).toReal =
      c * (TauCeti.wassersteinEDist 1 μ ν).toReal :=
  wassersteinEDist_toReal_map_bijective_lip (g := (c⁻¹ • ·)) measurable_edist measurable_edist hc
    (by fun_prop) (by fun_prop)
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
        Real.coe_toNNReal c hc.le])
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hc), Real.coe_toNNReal c⁻¹ (inv_nonneg.2 hc.le)])
    (funext fun x ↦ inv_smul_smul₀ hc.ne' x) μ ν

private lemma unitSphereMaxSlicedW1_map_smul {d : ℕ} {c : ℝ} (hc : 0 < c)
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞)
    (hfin_c : TauCeti.wassersteinEDist 1 (μ.map (c • ·)) (ν.map (c • ·)) ≠ ∞) :
    unitSphereMaxSlicedW1 (μ.map (c • ·)) (ν.map (c • ·)) =
      c * unitSphereMaxSlicedW1 μ ν := by
  have hslice : ∀ θ : EuclideanSpace ℝ (Fin d),
      (TauCeti.wassersteinEDist 1
        ((μ.map (c • ·)).map fun x ↦ ⟪x, θ⟫) ((ν.map (c • ·)).map fun x ↦ ⟪x, θ⟫)).toReal =
      c * (TauCeti.wassersteinEDist 1
        (μ.map fun x ↦ ⟪x, θ⟫) (ν.map fun x ↦ ⟪x, θ⟫)).toReal := by
    intro θ
    have hmap_eq : ∀ ρ : Measure (EuclideanSpace ℝ (Fin d)),
        (ρ.map (c • ·)).map (fun x ↦ ⟪x, θ⟫) =
        (ρ.map fun x ↦ ⟪x, θ⟫).map (fun t : ℝ ↦ c * t) := by
      intro ρ
      rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
      exact Measure.map_congr (ae_of_all _ fun x ↦ by simp [inner_smul_left])
    rw [hmap_eq μ, hmap_eq ν]
    exact wassersteinEDist_toReal_map_bijective_lip (g := fun t : ℝ ↦ c⁻¹ * t)
      measurable_edist measurable_edist hc (by fun_prop) (by fun_prop)
      (LipschitzWith.of_dist_le_mul fun a b ↦ by
        simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc,
          Real.coe_toNNReal c hc.le, le_rfl])
      (LipschitzWith.of_dist_le_mul fun a b ↦ by
        simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hc),
          Real.coe_toNNReal c⁻¹ (inv_nonneg.2 hc.le), le_rfl])
      (funext fun t ↦ by
        dsimp only [Function.comp_apply, id_eq]; rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
      _ _
  refine le_antisymm ?_ ?_
  · refine unitSphereMaxSlicedW1_le
      (mul_nonneg hc.le (unitSphereMaxSlicedW1_nonneg μ ν)) fun θ hθ ↦ ?_
    rw [hslice θ]; exact mul_le_mul_of_nonneg_left (le_unitSphereMaxSlicedW1 hfin hθ) hc.le
  · have hback : unitSphereMaxSlicedW1 μ ν ≤
        c⁻¹ * unitSphereMaxSlicedW1 (μ.map (c • ·)) (ν.map (c • ·)) := by
      refine unitSphereMaxSlicedW1_le
        (mul_nonneg (inv_nonneg.2 hc.le) (unitSphereMaxSlicedW1_nonneg _ _)) fun θ hθ ↦ ?_
      rw [le_inv_mul_iff₀ hc, ← hslice θ]; exact le_unitSphereMaxSlicedW1 hfin_c hθ
    calc c * unitSphereMaxSlicedW1 μ ν
        ≤ c * (c⁻¹ * unitSphereMaxSlicedW1 (μ.map (c • ·)) (ν.map (c • ·))) := by gcongr
      _ = unitSphereMaxSlicedW1 (μ.map (c • ·)) (ν.map (c • ·)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- **Theorem 1.1** (Bobkov–Götze, `arXiv:2412.10276`, Section 1, Equations (1.4)–(1.5)):
Suppose $\mu, \nu$ are probability measures on $\mathbb{R}^d$ satisfying
$(\int \|x\|^p \, d\mu)^{1/p} \le b$ and $(\int \|y\|^p \, d\nu)^{1/p} \le b$ for some $p > 1$
and $b \ge 0$. Then
$$W_1(\mu, \nu) \le 18 \, b^{1 - \alpha} \sup_{\|\theta\| = 1}
  W_1(\langle \cdot, \theta \rangle_\# \mu, \langle \cdot, \theta \rangle_\# \nu)^\alpha,$$
where $\alpha = \frac{2}{d p^* + 2}$ and $p^* = \frac{p}{p - 1}$. -/
theorem cramerWold_wassersteinEDist_le {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {p b : ℝ} (hp : 1 < p) (hb : 0 ≤ b)
    (hintμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) μ)
    (hintν : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ν)
    (hmomμ : (∫ x, ‖x‖ ^ p ∂μ) ^ (1 / p) ≤ b)
    (hmomν : (∫ x, ‖x‖ ^ p ∂ν) ^ (1 / p) ≤ b) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      18 * b ^ (1 - cramerWoldAlpha d p) *
        (unitSphereMaxSlicedW1 μ ν) ^ (cramerWoldAlpha d p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hfmμ := hasFiniteMoment_one_of_rpow_le hp hintμ
  have hfmν := hasFiniteMoment_one_of_rpow_le hp hintν
  have hfin : TauCeti.wassersteinEDist 1 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hfmμ).mp hfmν
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · have hae_zero : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ρ →
        (∫ x, ‖x‖ ^ p ∂ρ) ^ (1 / p) ≤ 0 → ∀ᵐ x ∂ρ, x = 0 := by
      intro ρ _ hintρ hmomρ
      have hint_nn : 0 ≤ ∫ x, ‖x‖ ^ p ∂ρ :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) p
      have hint_zero : ∫ x, ‖x‖ ^ p ∂ρ = 0 := by
        by_contra hne
        linarith [Real.rpow_pos_of_pos (lt_of_le_of_ne hint_nn (Ne.symm hne)) (1 / p)]
      have h0 := (integral_eq_zero_iff_of_nonneg
        (fun x ↦ Real.rpow_nonneg (norm_nonneg x) p) hintρ).1 hint_zero
      filter_upwards [h0] with x hx
      exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg x) hp0.ne').1 hx)
    have hμ0 := hae_zero μ hintμ hmomμ
    have hν0 := hae_zero ν hintν hmomν
    have hw0 : (TauCeti.wassersteinEDist 1 μ ν).toReal = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      rw [TauCeti.wassersteinEDist_one_eq_iSup_apply_eq_zero hfmμ hfmν 0]
      refine ENNReal.toReal_le_of_le_ofReal le_rfl
        (iSup₂_le fun u _ ↦ iSup_le fun hu0 ↦ ENNReal.ofReal_le_ofReal ?_)
      have h1 : ∫ x, u x ∂μ = 0 := integral_eq_zero_of_ae (hμ0.mono fun x hx ↦ by simp [hx, hu0])
      have h2 : ∫ x, u x ∂ν = 0 := integral_eq_zero_of_ae (hν0.mono fun x hx ↦ by simp [hx, hu0])
      linarith
    rw [hw0]; have hM_nn := unitSphereMaxSlicedW1_nonneg μ ν; positivity
  · let c : ℝ := b⁻¹
    have hc : 0 < c := inv_pos.2 hbpos
    have hscale_int : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ρ →
        (∫ x, ‖x‖ ^ p ∂ρ) ^ (1 / p) ≤ b →
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) (ρ.map (c • ·)) ∧
          ∫ x, ‖x‖ ^ p ∂(ρ.map (c • ·)) ≤ 1 := by
      intro ρ _ hintρ hmomρ
      have hcongr : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖c • x‖ ^ p) =
          fun x ↦ c ^ p * ‖x‖ ^ p := funext fun x ↦ by
        simp [norm_smul, abs_of_pos hc, Real.mul_rpow hc.le (norm_nonneg x)]
      have hint_c : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) (ρ.map (c • ·)) := by
        rw [integrable_map_measure (continuous_norm.rpow_const
          (fun _ ↦ Or.inr hp0.le)).aestronglyMeasurable (by fun_prop)]
        change Integrable (fun x ↦ ‖c • x‖ ^ p) ρ; rw [hcongr]; exact hintρ.const_mul (c ^ p)
      refine ⟨hint_c, ?_⟩
      rw [integral_map (by fun_prop) (continuous_norm.rpow_const
        (fun _ ↦ Or.inr hp0.le)).aestronglyMeasurable, hcongr, integral_const_mul]
      have hint_nn : 0 ≤ ∫ x, ‖x‖ ^ p ∂ρ :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) p
      have hmom_bp : ∫ x, ‖x‖ ^ p ∂ρ ≤ b ^ p := by
        calc ∫ x, ‖x‖ ^ p ∂ρ = ((∫ x, ‖x‖ ^ p ∂ρ) ^ (1 / p)) ^ p := by
              rw [← Real.rpow_mul hint_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
          _ ≤ b ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn _) hmomρ hp0.le
      calc c ^ p * ∫ x, ‖x‖ ^ p ∂ρ ≤ c ^ p * b ^ p := by gcongr
        _ = (c * b) ^ p := (Real.mul_rpow hc.le hbpos.le).symm
        _ = 1 := by dsimp only [c]; rw [inv_mul_cancel₀ hbpos.ne', Real.one_rpow]
    obtain ⟨hintμ_c, hmomμ_c⟩ := hscale_int μ hintμ hmomμ
    obtain ⟨hintν_c, hmomν_c⟩ := hscale_int ν hintν hmomν
    have hfin_c : TauCeti.wassersteinEDist 1 (μ.map (c • ·)) (ν.map (c • ·)) ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist (hasFiniteMoment_one_of_rpow_le hp hintμ_c)).mp
        (hasFiniteMoment_one_of_rpow_le hp hintν_c)
    have hunit := cramerWold_wassersteinEDist_le_unit hp hintμ_c hintν_c hmomμ_c hmomν_c
    rw [unitSphereMaxSlicedW1_map_smul hc hfin hfin_c,
      Real.mul_rpow hc.le (unitSphereMaxSlicedW1_nonneg μ ν)] at hunit
    have hw_eq : (TauCeti.wassersteinEDist 1 μ ν).toReal =
        b * (TauCeti.wassersteinEDist 1 (μ.map (c • ·)) (ν.map (c • ·))).toReal := by
      rw [wassersteinEDist_toReal_map_smul hc μ ν]
      dsimp only [c]; rw [← mul_assoc, mul_inv_cancel₀ hbpos.ne', one_mul]
    calc (TauCeti.wassersteinEDist 1 μ ν).toReal
        = b * (TauCeti.wassersteinEDist 1 (μ.map (c • ·)) (ν.map (c • ·))).toReal := hw_eq
      _ ≤ b * (18 * (c ^ cramerWoldAlpha d p *
            (unitSphereMaxSlicedW1 μ ν) ^ cramerWoldAlpha d p)) := by gcongr
      _ = 18 * (b * b ^ (-cramerWoldAlpha d p)) *
            (unitSphereMaxSlicedW1 μ ν) ^ cramerWoldAlpha d p := by
          dsimp only [c]; rw [Real.inv_rpow hbpos.le, ← Real.rpow_neg hbpos.le]; ring
      _ = 18 * b ^ (1 - cramerWoldAlpha d p) *
            (unitSphereMaxSlicedW1 μ ν) ^ cramerWoldAlpha d p := by
          congr 2
          nth_rw 1 [← Real.rpow_one b]
          rw [← Real.rpow_add hbpos]
          ring_nf

end MainTheorem

/-! ### 2. Bounded-Support and $L^2$ Isotropic Corollaries (Section 1, Equation (1.6)) -/

section Corollaries

/-- **Equation (1.6)** (Bobkov–Götze, `arXiv:2412.10276`, Section 1):
If $\mu, \nu$ are probability measures on $\mathbb{R}^d$ supported on the closed unit ball $B_1$
($\|x\| \le 1$ almost surely), then
$$W_1(\mu, \nu) \le 18 \sup_{\|\theta\| = 1}
  W_1(\langle \cdot, \theta \rangle_\# \mu,
    \langle \cdot, \theta \rangle_\# \nu)^{\frac{2}{d + 2}}.$$ -/
theorem cramerWold_wassersteinEDist_le_of_supported_unitBall {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : ∀ᵐ x ∂μ, ‖x‖ ≤ 1) (hν : ∀ᵐ y ∂ν, ‖y‖ ≤ 1) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      18 * (unitSphereMaxSlicedW1 μ ν) ^ ((2 : ℝ) / ((d : ℝ) + 2)) := by
  have hbound_p : ∀ {p : ℝ}, 1 < p →
      (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
        18 * (unitSphereMaxSlicedW1 μ ν) ^ (cramerWoldAlpha d p) := by
    intro p hp
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hmom_aux : ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        (∀ᵐ x ∂ρ, ‖x‖ ≤ 1) →
        Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ρ ∧
          (∫ x, ‖x‖ ^ p ∂ρ) ^ (1 / p) ≤ 1 := by
      intro ρ _ hρ
      have hint : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ p) ρ := by
        refine Integrable.of_bound (continuous_norm.rpow_const
          (fun _ ↦ Or.inr hp0.le)).aestronglyMeasurable 1 ?_
        filter_upwards [hρ] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) p)]
        simpa using Real.rpow_le_rpow (norm_nonneg x) hx hp0.le
      refine ⟨hint, ?_⟩
      have hint_le : ∫ x, ‖x‖ ^ p ∂ρ ≤ 1 :=
        (integral_mono_ae hint (integrable_const 1)
          (hρ.mono fun x hx ↦ by simpa using Real.rpow_le_rpow (norm_nonneg x) hx hp0.le)).trans_eq
          (by simp)
      have hint_nn : 0 ≤ ∫ x, ‖x‖ ^ p ∂ρ :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg x) p
      simpa using Real.rpow_le_rpow hint_nn hint_le (by positivity : 0 ≤ 1 / p)
    obtain ⟨hintμ, hmomμ⟩ := hmom_aux μ hμ
    obtain ⟨hintν, hmomν⟩ := hmom_aux ν hν
    simpa using cramerWold_wassersteinEDist_le hp zero_le_one hintμ hintν hmomμ hmomν
  set M : ℝ := unitSphereMaxSlicedW1 μ ν
  have hM_nn : 0 ≤ M := unitSphereMaxSlicedW1_nonneg μ ν
  rcases eq_or_lt_of_le hM_nn with hM0 | hMpos
  · have h2 := hbound_p (p := 2) (by norm_num)
    have hα2 : cramerWoldAlpha d 2 ≠ 0 := (cramerWoldAlpha_pos d (by norm_num)).ne'
    rw [← hM0, Real.zero_rpow (by positivity : (2 : ℝ) / ((d : ℝ) + 2) ≠ 0), mul_zero]
    simpa [M, ← hM0, Real.zero_rpow hα2] using h2
  · have hconj_lim : Tendsto cramerWoldConjugate atTop (𝓝 1) := by
      have h1 : ∀ᶠ p : ℝ in atTop, cramerWoldConjugate p = 1 + 1 / (p - 1) := by
        filter_upwards [eventually_gt_atTop 1] with p hp
        rw [cramerWoldConjugate_def]; field_simp [(sub_pos.2 hp).ne']; ring
      rw [tendsto_congr' h1]
      have hinv : Tendsto (fun p : ℝ ↦ 1 / (p - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
      simpa using hinv.const_add 1
    have halpha_lim : Tendsto (fun p : ℝ ↦ cramerWoldAlpha d p) atTop
        (𝓝 ((2 : ℝ) / ((d : ℝ) + 2))) := by
      have hden : Tendsto (fun p : ℝ ↦ (d : ℝ) * cramerWoldConjugate p + 2) atTop
          (𝓝 ((d : ℝ) * 1 + 2)) := (hconj_lim.const_mul (d : ℝ)).add_const 2
      have hdiv :=
        (tendsto_const_nhds (x := (2 : ℝ))).div hden (by positivity : (d : ℝ) * 1 + 2 ≠ 0)
      simp only [cramerWoldAlpha_def, mul_one] at hdiv ⊢; exact hdiv
    have hrhs_lim : Tendsto (fun p : ℝ ↦ 18 * M ^ (cramerWoldAlpha d p)) atTop
        (𝓝 (18 * M ^ ((2 : ℝ) / ((d : ℝ) + 2)))) :=
      (((continuous_const.rpow continuous_id (fun _ ↦ Or.inl hMpos.ne')).tendsto _).comp
        halpha_lim).const_mul 18
    exact ge_of_tendsto hrhs_lim
      (eventually_gt_atTop 1 |>.mono fun _ hp ↦ hbound_p hp)

/-- **$L^2$ Isotropic Corollary** (Bobkov–Götze, `arXiv:2412.10276`, Section 1):
If $\mu, \nu$ are probability measures on $\mathbb{R}^d$ satisfying $\int \|x\|^2 \, d\mu \le d$
and $\int \|y\|^2 \, d\nu \le d$, then
$$W_1(\mu, \nu) \le 18 \sqrt{d} \sup_{\|\theta\| = 1}
  W_1(\langle \cdot, \theta \rangle_\# \mu,
    \langle \cdot, \theta \rangle_\# \nu)^{\frac{1}{d + 1}}.$$ -/
theorem cramerWold_wassersteinEDist_le_of_secondMoment_le_dim {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hintμ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ)
    (hintν : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ν)
    (hmomμ : ∫ x, ‖x‖ ^ 2 ∂μ ≤ d)
    (hmomν : ∫ x, ‖x‖ ^ 2 ∂ν ≤ d) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal ≤
      18 * Real.sqrt d * (unitSphereMaxSlicedW1 μ ν) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by
  have hcast_fun : ∀ ρ : Measure (EuclideanSpace ℝ (Fin d)),
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) ρ →
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (2 : ℝ)) ρ := fun ρ h ↦ by
    simpa [Real.rpow_two] using h
  have hmom_aux : ∀ ρ : Measure (EuclideanSpace ℝ (Fin d)),
      ∫ x, ‖x‖ ^ 2 ∂ρ ≤ d →
      (∫ x, ‖x‖ ^ (2 : ℝ) ∂ρ) ^ (1 / (2 : ℝ)) ≤ Real.sqrt d := by
    intro ρ hρ; simp only [Real.rpow_two]; rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hρ (by norm_num)
  have hmain := cramerWold_wassersteinEDist_le (p := 2) (b := Real.sqrt d) (by norm_num)
    (Real.sqrt_nonneg _) (hcast_fun μ hintμ) (hcast_fun ν hintν)
    (hmom_aux μ hmomμ) (hmom_aux ν hmomν)
  have hα2 : cramerWoldAlpha d 2 = (1 : ℝ) / ((d : ℝ) + 1) := by
    rw [cramerWoldAlpha_def, cramerWoldConjugate_def]
    field_simp [(by positivity : (d : ℝ) * (2 / (2 - 1)) + 2 ≠ 0)]; ring
  rw [hα2] at hmain
  have hM_nn := unitSphereMaxSlicedW1_nonneg μ ν
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simpa [unitSphereMaxSlicedW1_zero_dim] using hmain
  · have hsqrt1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (Nat.one_le_cast.2 hdpos)
    have hexp_le : 1 - (1 : ℝ) / ((d : ℝ) + 1) ≤ 1 := by
      have : 0 ≤ (1 : ℝ) / ((d : ℝ) + 1) := by positivity
      linarith
    have hpow_le : (Real.sqrt d) ^ (1 - (1 : ℝ) / ((d : ℝ) + 1)) ≤ Real.sqrt d := by
      simpa using Real.rpow_le_rpow_of_exponent_le hsqrt1 hexp_le
    calc (TauCeti.wassersteinEDist 1 μ ν).toReal
        ≤ 18 * (Real.sqrt d) ^ (1 - (1 : ℝ) / ((d : ℝ) + 1)) *
            (unitSphereMaxSlicedW1 μ ν) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := hmain
      _ ≤ 18 * Real.sqrt d *
            (unitSphereMaxSlicedW1 μ ν) ^ ((1 : ℝ) / ((d : ℝ) + 1)) := by gcongr

end Corollaries

end Papers.arxiv_2412_10276
