module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alonso-Orán, Rafael
   Granero-Belinchón, "Well-posedness and decay for a nonlinear propagation wave model in
   atmospheric flows", arXiv:2401.09564, https://arxiv.org/abs/2401.09564. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09564.Defs
public import Papers.arxiv_2401_09564.PointwiseDecay
public import Papers.arxiv_2401_09564.EnergyEstimates
public import Papers.arxiv_2401_09564.WienerSpaces
public import Papers.arxiv_2401_09564.Counterexamples
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Formal Refutations of Irreparably False Claims and Non-Vacuity Witnesses

Standard-Lean-axiom (`propext`, `Classical.choice`, `Quot.sound`) refutations of the irreparably
false claims in `arXiv:2401.09564v1`, together with joint non-vacuity witnesses inhabiting all
standing solution and regularity hypotheses on $\Omega = (0, 2\pi) \times (0, 1)$.
-/

public section

namespace Papers.arxiv_2401_09564

open MeasureTheory Set Real intervalIntegral Topology

/-! ### Reusable Analytic, Derivative, and Integral Helpers -/

private theorem abs_mul_le_of_le_one {a x : ℝ} (hx : |x| ≤ 1) : |a * x| ≤ |a| := by
  rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) hx

private theorem abs_mul_mul_le_of_le_one {a x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |a * x * y| ≤ |a| := (abs_mul_le_of_le_one hy).trans (abs_mul_le_of_le_one hx)

private theorem abs_sin_sq_le_one (x : ℝ) : |Real.sin x ^ 2| ≤ 1 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one x)

private theorem abs_exp_combo_le {a b t r₁ r₂ u v : ℝ} (hr : r₁ ≤ r₂) (ht : 0 ≤ t)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |a * Real.exp (-r₁ * t) * u + b * Real.exp (-r₂ * t) * v| ≤
      (|a| + |b|) * Real.exp (-r₁ * t) := by
  have h1 : |a * Real.exp (-r₁ * t) * u| ≤ |a| * Real.exp (-r₁ * t) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (by positivity) hu
  have h2 : |b * Real.exp (-r₂ * t) * v| ≤ |b| * Real.exp (-r₁ * t) := by
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity) hv).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg b))
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private theorem abs_exp_sub_le (a b : ℝ) {t r₁ r₂ u v : ℝ} (hr : r₁ ≤ r₂) (ht : 0 ≤ t)
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |a * Real.exp (-r₁ * t) * u - b * Real.exp (-r₂ * t) * v| ≤
      (|a| + |b|) * Real.exp (-r₁ * t) := by
  rw [sub_eq_add_neg, ← neg_mul, ← neg_mul]
  exact (abs_exp_combo_le hr ht hu hv).trans_eq (by rw [abs_neg])

private theorem scaled_lt_delta (A K ε δ : ℝ) (hAK : A ≤ K) (hK : 0 < K) (hε0 : 0 < ε)
    (hε_δ : ε ≤ δ / (2 * K)) : A * ε < δ := by
  have h1 : A * ε ≤ K * ε := mul_le_mul_of_nonneg_right hAK hε0.le
  have h2 : K * ε ≤ δ / 2 := (mul_le_mul_of_nonneg_left hε_δ hK.le).trans_eq (by field_simp)
  linarith [mul_pos hK hε0]

private theorem hasDerivAt_sin_mul (c y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t)) (c * Real.cos (c * y)) y :=
  ((Real.hasDerivAt_sin (c * y)).comp y (by simpa using (hasDerivAt_id y).const_mul c)).congr_deriv
    (by ring)

private theorem hasDerivAt_cos_mul (c y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (c * t)) (-c * Real.sin (c * y)) y :=
  ((Real.hasDerivAt_cos (c * y)).comp y (by simpa using (hasDerivAt_id y).const_mul c)).congr_deriv
    (by ring)

private theorem hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
  ((Real.hasDerivAt_exp (c * t)).comp t (by simpa using (hasDerivAt_id t).const_mul c)).congr_deriv
    (by ring)

private theorem hasDerivAt_sin_sq_mul (c y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (c * t) ^ 2)
      (2 * c * Real.sin (c * y) * Real.cos (c * y)) y :=
  ((hasDerivAt_sin_mul c y).pow 2).congr_deriv (by push_cast; ring)

private theorem channelIntegral_const (c : ℝ) : channelIntegral (fun _ ↦ c) = 2 * π * c := by
  rw [channelIntegral_def]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul, mul_assoc]

private theorem channelIntegral_eq_two_pi_mul {f : ℝ × ℝ → ℝ} {c : ℝ}
    (hc : ∀ x : ℝ, (∫ y in (0 : ℝ)..1, f (x, y)) = c) : channelIntegral f = 2 * π * c := by
  rw [channelIntegral_def]; simp_rw [hc]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]

private theorem integral_const_mul_add_const_mul {f g : ℝ → ℝ} (a b : ℝ)
    (hf : Continuous f) (hg : Continuous g) :
    (∫ y in (0 : ℝ)..1, a * f y + b * g y) =
      a * (∫ y in (0 : ℝ)..1, f y) + b * (∫ y in (0 : ℝ)..1, g y) := by
  rw [intervalIntegral.integral_add ((hf.const_mul a).intervalIntegrable 0 1)
    ((hg.const_mul b).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem l2NormSq_le_of_abs_le {f : ℝ × ℝ → ℝ} {M : ℝ} (hf : Continuous f)
    (hbd : ∀ z ∈ closedChannelDomain, |f z| ≤ M) : l2NormSq f ≤ 2 * π * M ^ 2 := by
  rw [l2NormSq_def]
  have hle : channelIntegral (fun z ↦ f z ^ 2) ≤ channelIntegral (fun _ ↦ M ^ 2) :=
    channelIntegral_mono (hf.pow 2) continuous_const fun z hz ↦ by
      rw [← sq_abs (f z)]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd z hz) 2
  rwa [channelIntegral_const] at hle

private theorem linfNorm_le_of_abs_le {f : ℝ × ℝ → ℝ} {M : ℝ}
    (hbd : ∀ z ∈ closedChannelDomain, |f z| ≤ M) : linfNorm f ≤ M := by
  rw [linfNorm_def]; refine csSup_le (closedChannelDomain_nonempty.image (fun z ↦ |f z|)) ?_
  rintro _ ⟨z, hz, rfl⟩; exact hbd z hz

private theorem quarterPoint_mem_channelDomain : (π, (1 / 4 : ℝ)) ∈ channelDomain := by
  rw [mem_channelDomain_iff]; exact ⟨⟨pi_pos, by linarith [pi_pos]⟩, ⟨by norm_num, by norm_num⟩⟩

private theorem linfNorm_eq_of_at_quarterPoint {f : ℝ × ℝ → ℝ} {M : ℝ} (hf : Continuous f)
    (hM : 0 ≤ M) (hat : f (π, (1 / 4 : ℝ)) = M)
    (hbd : ∀ z ∈ closedChannelDomain, |f z| ≤ M) : linfNorm f = M := by
  have hpt := abs_le_linfNorm
    (channelDomain_subset_closedChannelDomain quarterPoint_mem_channelDomain)
    (isCompact_closedChannelDomain.image hf.abs).bddAbove
  rw [hat, abs_of_nonneg hM] at hpt; exact le_antisymm (linfNorm_le_of_abs_le hbd) hpt

private theorem contDiff_partX_of_contDiff {f : ℝ × ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (partX f) := by
  rw [show partX f = fun z ↦ fderiv ℝ f z (1, 0) from funext fun z ↦ by
    rw [partX_def]
    exact ((hf.differentiable (by positivity) z).hasFDerivAt.comp_hasDerivAt z.1
      (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 z.2))).deriv]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

private theorem contDiff_partY_of_contDiff {f : ℝ × ℝ → ℝ} {n : ℕ}
    (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (partY f) := by
  rw [show partY f = fun z ↦ fderiv ℝ f z (0, 1) from funext fun z ↦ by
    rw [partY_def]
    exact ((hf.differentiable (by positivity) z).hasFDerivAt.comp_hasDerivAt z.2
      (HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2))).deriv]
  exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

private theorem continuous_laplacian2D_of_contDiff2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (laplacian2D f) := by
  rw [show laplacian2D f = fun z ↦ partX (partX f) z + partY (partY f) z from funext fun z ↦ by
    rw [laplacian2D_def, partXX_def, partYY_def]]
  exact (contDiff_partX_of_contDiff (n := 0)
      (contDiff_partX_of_contDiff (n := 1) hf)).continuous.add
    (contDiff_partY_of_contDiff (n := 0) (contDiff_partY_of_contDiff (n := 1) hf)).continuous

private theorem h1NormSq_lt_of_bounds {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (M₀ M₁ M₂ K ε δ : ℝ) (hAK : 2 * π * (M₀ ^ 2 + M₁ ^ 2 + M₂ ^ 2) ≤ K) (hK : 0 < K)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (hε_δ : ε ≤ δ / (2 * K))
    (h0 : ∀ z ∈ closedChannelDomain, |f z| ≤ M₀ * ε)
    (h1 : ∀ z ∈ closedChannelDomain, |partX f z| ≤ M₁ * ε)
    (h2 : ∀ z ∈ closedChannelDomain, |partY f z| ≤ M₂ * ε) : h1NormSq f < δ := by
  have h1le : h1NormSq f ≤ (2 * π * (M₀ ^ 2 + M₁ ^ 2 + M₂ ^ 2)) * ε ^ 2 := by
    rw [h1NormSq_def, dotH1NormSq_def]
    linarith [l2NormSq_le_of_abs_le hf.continuous h0,
      l2NormSq_le_of_abs_le (contDiff_partX_of_contDiff (n := 0) hf).continuous h1,
      l2NormSq_le_of_abs_le (contDiff_partY_of_contDiff (n := 0) hf).continuous h2]
  have hle : (2 * π * (M₀ ^ 2 + M₁ ^ 2 + M₂ ^ 2)) * ε ^ 2 ≤ K * ε :=
    (mul_le_mul_of_nonneg_left (by nlinarith : ε ^ 2 ≤ ε) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hAK hε0.le)
  exact (h1le.trans hle).trans_lt (scaled_lt_delta K K ε δ le_rfl hK hε0 hε_δ)

private theorem continuous_channelIntegral_parametric {g : ℝ → ℝ × ℝ → ℝ}
    (hg : Continuous fun p : ℝ × (ℝ × ℝ) ↦ g p.1 p.2) :
    Continuous fun t ↦ channelIntegral (g t) := by
  have hinner := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (q : ℝ × ℝ) (y : ℝ) ↦ g q.1 (q.2, y))
    (hg.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) 0 1
  simpa [channelIntegral_def] using
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun t x ↦ ∫ y in (0 : ℝ)..1, g t (x, y)) hinner 0 (2 * π)

private theorem integral_exp_neg_const_le {r T : ℝ} (hr : 0 < r) :
    (∫ t in (0 : ℝ)..T, Real.exp (-r * t)) ≤ 1 / r := by
  let F : ℝ → ℝ := fun t ↦ -Real.exp (-r * t) / r; have hr_ne : r ≠ 0 := hr.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun t _ ↦
      ((hasDerivAt_exp_mul (-r) t).neg.div_const r).congr_deriv (by field_simp))
      (Continuous.intervalIntegrable (by fun_prop) 0 T),
    show F T - F 0 = (1 - Real.exp (-r * T)) / r by dsimp [F]; rw [mul_zero, Real.exp_zero]; ring]
  exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-r * T)]) hr.le

private theorem hasGlobalH1L2H2Regularity_of_exp_decay (C₀ C₁ C₂ r : ℝ) {u : ℝ → ℝ × ℝ → ℝ}
    (hr : 0 < r) (hu_cd1 : ∀ t, ContDiff ℝ 1 (u t))
    (hcont_u : Continuous fun p : ℝ × (ℝ × ℝ) ↦ u p.1 p.2)
    (hcont_uy : Continuous fun p : ℝ × (ℝ × ℝ) ↦ partY (u p.1) p.2)
    (hcont_uyy : Continuous fun p : ℝ × (ℝ × ℝ) ↦ partYY (u p.1) p.2)
    (hx0 : ∀ t z, partX (u t) z = 0) (hxx0 : ∀ t z, partXX (u t) z = 0)
    (hxy0 : ∀ t z, partXY (u t) z = 0)
    (hu_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ z, |u t z| ≤ C₀ * Real.exp (-r * t))
    (huy_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ z, |partY (u t) z| ≤ C₁ * Real.exp (-r * t))
    (huyy_bd : ∀ {t : ℝ}, 0 ≤ t → ∀ z, |partYY (u t) z| ≤ C₂ * Real.exp (-r * t)) :
    HasGlobalH1L2H2Regularity u := by
  have h0 : ∀ g : ℝ → ℝ × ℝ → ℝ, (∀ t z, g t z = 0) → ∀ t, l2NormSq (g t) = 0 :=
    fun g hg t ↦ by simp [l2NormSq_def, hg t]
  have hc0 : ∀ g : ℝ → ℝ × ℝ → ℝ, (∀ t z, g t z = 0) → Continuous fun t ↦ l2NormSq (g t) :=
    fun g hg ↦ (funext (h0 g hg)) ▸ continuous_const
  have hcl2 : ∀ {g : ℝ → ℝ × ℝ → ℝ}, Continuous (fun p : ℝ × (ℝ × ℝ) ↦ g p.1 p.2) →
      Continuous fun t ↦ l2NormSq (g t) := fun hg ↦ by
    simp_rw [l2NormSq_def]; exact continuous_channelIntegral_parametric (hg.pow 2)
  have hcont_h1 : Continuous fun t ↦ h1NormSq (u t) := by
    simp_rw [h1NormSq_def, dotH1NormSq_def]
    exact (hcl2 hcont_u).add ((hc0 _ hx0).add (hcl2 hcont_uy))
  have hcont_h2 : Continuous fun t ↦ h2NormSq (u t) := by
    simp_rw [h2NormSq_def, dotH2NormSq_def]
    exact (hcl2 hcont_u).add (((hc0 _ hxx0).add (continuous_const.mul (hc0 _ hxy0))).add
      (hcl2 hcont_uyy))
  have hl2_exp : ∀ (g : ℝ × ℝ → ℝ) {C t : ℝ}, Continuous g →
      (∀ z, |g z| ≤ C * Real.exp (-r * t)) →
      l2NormSq g ≤ 2 * π * C ^ 2 * Real.exp (-(2 * r) * t) := fun g {C t} hg hbd ↦
    (l2NormSq_le_of_abs_le hg fun z _ ↦ hbd z).trans_eq (by
      rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-r * t) = -(2 * r) * t by ring]; ring)
  have hh1_le : ∀ {t : ℝ}, 0 ≤ t →
      h1NormSq (u t) ≤ 2 * π * (C₀ ^ 2 + C₁ ^ 2) * Real.exp (-(2 * r) * t) := fun {t} ht ↦ by
    rw [h1NormSq_def, dotH1NormSq_def, h0 _ hx0 t, zero_add]
    linarith [hl2_exp (u t) (hcont_u.comp (continuous_const.prodMk continuous_id)) (hu_bd ht),
      hl2_exp (partY (u t)) (hcont_uy.comp (continuous_const.prodMk continuous_id)) (huy_bd ht)]
  have hh2_le : ∀ {t : ℝ}, 0 ≤ t →
      h2NormSq (u t) ≤ 2 * π * (C₀ ^ 2 + C₂ ^ 2) * Real.exp (-(2 * r) * t) := fun {t} ht ↦ by
    rw [h2NormSq_def, dotH2NormSq_def, h0 _ hxx0 t, h0 _ hxy0 t, mul_zero, add_zero, zero_add]
    linarith [hl2_exp (u t) (hcont_u.comp (continuous_const.prodMk continuous_id)) (hu_bd ht),
      hl2_exp (partYY (u t)) (hcont_uyy.comp (continuous_const.prodMk continuous_id)) (huyy_bd ht)]
  let B₂ : ℝ := 2 * π * (C₀ ^ 2 + C₂ ^ 2)
  refine
    { continuous_h1 := hcont_h1.continuousOn
      continuous_h1_diff := fun t₀ _ ↦ by
        have hdx : ∀ s (z : ℝ × ℝ), DifferentiableAt ℝ (fun x ↦ u s (x, z.2)) z.1 := fun s z ↦
          (((hu_cd1 s).differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.1
            ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).differentiableAt
        have hdy : ∀ s (z : ℝ × ℝ), DifferentiableAt ℝ (fun y ↦ u s (z.1, y)) z.2 := fun s z ↦
          (((hu_cd1 s).differentiable one_ne_zero z).hasFDerivAt.comp_hasDerivAt z.2
            ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).differentiableAt
        have hdiff_x : ∀ t z, partX (fun w ↦ u t w - u t₀ w) z = 0 := fun t z ↦ by
          rw [partX_def, deriv_fun_sub (hdx t z) (hdx t₀ z), ← partX_def, ← partX_def,
            hx0 t z, hx0 t₀ z, sub_self]
        have hdiff_y : ∀ t, partY (fun w ↦ u t w - u t₀ w) =
            fun z ↦ partY (u t) z - partY (u t₀) z :=
          fun t ↦ funext fun z ↦ by
            rw [partY_def, deriv_fun_sub (hdy t z) (hdy t₀ z), ← partY_def, ← partY_def]
        have hcont_d : Continuous fun t ↦ h1NormSq (fun z ↦ u t z - u t₀ z) := by
          simp_rw [h1NormSq_def, dotH1NormSq_def, h0 _ hdiff_x, zero_add, hdiff_y]
          exact (hcl2 (g := fun t z ↦ u t z - u t₀ z)
              (hcont_u.fun_sub (hcont_u.comp (continuous_const.prodMk continuous_snd)))).fun_add
            (hcl2 (g := fun t z ↦ partY (u t) z - partY (u t₀) z)
              (hcont_uy.fun_sub (hcont_uy.comp (continuous_const.prodMk continuous_snd))))
        simpa only [sub_self, h1NormSq_zero] using
          ((hcont_d.continuousAt (x := t₀)).continuousWithinAt (s := Ici (0 : ℝ))).tendsto
      bdd_h1 := ⟨2 * π * (C₀ ^ 2 + C₁ ^ 2), by positivity, fun t ht ↦
        (hh1_le ht).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
          (by positivity)).trans_eq (mul_one _))⟩
      bdd_l2_h2 := ⟨B₂ / (2 * r), by positivity, fun T _ ↦ hcont_h2.intervalIntegrable 0 T,
        fun T hT ↦ by
          have hint := intervalIntegral.integral_mono_on (μ := volume) hT
            (hcont_h2.intervalIntegrable 0 T) (Continuous.intervalIntegrable (by fun_prop) 0 T)
            fun t ht ↦ hh2_le ht.1
          rw [intervalIntegral.integral_const_mul] at hint
          exact hint.trans ((mul_le_mul_of_nonneg_left (integral_exp_neg_const_le
            (by linarith : 0 < 2 * r) (T := T)) (by positivity)).trans_eq (by ring))⟩ }

private theorem integral_sin_mul_pi (k : ℕ) (hk : k ≠ 0) :
    (∫ y in (0 : ℝ)..1, Real.sin ((k : ℝ) * π * y)) =
      (1 - Real.cos ((k : ℝ) * π)) / ((k : ℝ) * π) := by
  let a : ℝ := (k : ℝ) * π; have ha : a ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hk) pi_ne_zero
  rw [show (fun y : ℝ ↦ Real.sin ((k : ℝ) * π * y)) = fun y ↦ Real.sin (a * y) from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -Real.cos (a * t) / a)
      (fun y _ ↦ ((hasDerivAt_cos_mul a y).neg.div_const a).congr_deriv (by field_simp))
      (Continuous.intervalIntegrable (by fun_prop) 0 1), mul_zero, Real.cos_zero, mul_one]; ring

private theorem integral_sin_pi_one : (∫ y in (0 : ℝ)..1, Real.sin (π * y)) = 2 / π := by
  have h := integral_sin_mul_pi 1 one_ne_zero; rw [Nat.cast_one, one_mul, Real.cos_pi] at h
  linarith

private theorem integral_sin_three_pi_one :
    (∫ y in (0 : ℝ)..1, Real.sin (3 * π * y)) = 2 / (3 * π) := by
  have h := integral_sin_mul_pi 3 (by decide)
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
  have hcos : Real.cos (3 * π) = -1 := by
    rw [show 3 * π = π + 2 * π by ring, Real.cos_add_two_pi, Real.cos_pi]
  rw [hcos] at h; linarith

private theorem integral_sin_two_pi_one : (∫ y in (0 : ℝ)..1, Real.sin (2 * π * y)) = 0 := by
  have h := integral_sin_mul_pi 2 (by decide)
  rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, Real.cos_two_pi] at h; simp [h]

private theorem integral_sin_four_pi_sq_mul_sin_two_pi_one :
    (∫ y in (0 : ℝ)..1, Real.sin (4 * π * y) ^ 2 * Real.sin (2 * π * y)) = 0 := by
  let g : ℝ → ℝ := fun y ↦ Real.sin (4 * π * y) ^ 2 * Real.sin (2 * π * y)
  have hsym : ∀ y : ℝ, g (1 - y) = -g y := fun y ↦ by
    have h4 : Real.sin (4 * π * (1 - y)) = -Real.sin (4 * π * y) := by
      rw [show 4 * π * (1 - y) = (2 * π - 4 * π * y) + 2 * π by ring,
        Real.sin_add_two_pi, Real.sin_two_pi_sub]
    have h2 : Real.sin (2 * π * (1 - y)) = -Real.sin (2 * π * y) := by
      rw [show 2 * π * (1 - y) = 2 * π - 2 * π * y by ring, Real.sin_two_pi_sub]
    dsimp [g]; rw [h4, h2]; ring
  linarith [show (∫ y in (0 : ℝ)..1, g (1 - y)) = ∫ y in (0 : ℝ)..1, g y by
      rw [intervalIntegral.integral_comp_sub_left g 1]; simp,
    show (∫ y in (0 : ℝ)..1, g (1 - y)) = -(∫ y in (0 : ℝ)..1, g y) by
      simp_rw [hsym]; exact intervalIntegral.integral_neg]

private theorem integral_sin_four_pi_sq_mul_sin_two_pi_quarter :
    (∫ ξ in (0 : ℝ)..(1 / 4 : ℝ), Real.sin (4 * π * ξ) ^ 2 * Real.sin (2 * π * ξ)) =
      4 / (15 * π) := by
  let F : ℝ → ℝ := fun ξ ↦
    (2 / π) * (-Real.cos (2 * π * ξ) ^ 3 / 3 + Real.cos (2 * π * ξ) ^ 5 / 5)
  have hpi : π ≠ 0 := pi_ne_zero
  have hderiv : ∀ ξ ∈ uIcc (0 : ℝ) (1 / 4 : ℝ),
      HasDerivAt F (Real.sin (4 * π * ξ) ^ 2 * Real.sin (2 * π * ξ)) ξ := fun ξ _ ↦ by
    have hc := hasDerivAt_cos_mul (2 * π) ξ
    refine ((((hc.pow 3).neg.div_const 3).fun_add ((hc.pow 5).div_const 5)).const_mul
      (2 / π)).congr_deriv ?_
    have hsin4 : Real.sin (4 * π * ξ) = 2 * Real.sin (2 * π * ξ) * Real.cos (2 * π * ξ) := by
      rw [show 4 * π * ξ = 2 * (2 * π * ξ) by ring, Real.sin_two_mul]
    have hsc : Real.sin (2 * π * ξ) ^ 2 = 1 - Real.cos (2 * π * ξ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (2 * π * ξ)]
    rw [hsin4]; push_cast; rw [mul_pow, mul_pow, hsc]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 (1 / 4))]
  simp only [F, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.cos_pi_div_two, mul_zero,
    Real.cos_zero]; ring

private theorem tendsto_slice_nhdsLT {f : ℝ × ℝ → ℝ} (hf : Continuous f) (x₀ y₀ : ℝ) :
    Filter.Tendsto (fun y : ℝ ↦ f (x₀, y)) (𝓝[<] y₀) (𝓝 (f (x₀, y₀))) :=
  (hf.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt

/-! ### Refutation 1: Mean-Zero Conservation and Negativity of `spatialMin` -/

/-- Explicit smooth global solution with zero initial spatial mean whose spatial integral becomes
strictly positive for every $t > 0$ and whose spatial minimum equals $0$ for large $t$:
$$u(t, x, y) = \varepsilon \left(e^{-(\pi^2 \mu - \alpha) t} \sin(\pi y) -
3 e^{-(9\pi^2 \mu - \alpha) t} \sin(3\pi y)\right).$$ -/
noncomputable def meanNonZeroCounterexampleSol (μ α ε : ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  ε * (Real.exp (-(π ^ 2 * μ - α) * t) * Real.sin (π * z.2) -
    3 * Real.exp (-(9 * π ^ 2 * μ - α) * t) * Real.sin (3 * π * z.2))

theorem meanNonZeroCounterexampleSol_def (μ α ε : ℝ) :
    meanNonZeroCounterexampleSol μ α ε = fun t z ↦
      ε * (Real.exp (-(π ^ 2 * μ - α) * t) * Real.sin (π * z.2) -
        3 * Real.exp (-(9 * π ^ 2 * μ - α) * t) * Real.sin (3 * π * z.2)) := by rfl

@[simp]
theorem meanNonZeroCounterexampleSol_apply (μ α ε t : ℝ) (z : ℝ × ℝ) :
    meanNonZeroCounterexampleSol μ α ε t z =
      ε * (Real.exp (-(π ^ 2 * μ - α) * t) * Real.sin (π * z.2) -
        3 * Real.exp (-(9 * π ^ 2 * μ - α) * t) * Real.sin (3 * π * z.2)) := by rfl

private theorem partX_meanNonZeroCounterexampleSol (μ α ε t : ℝ) (z : ℝ × ℝ) :
    partX (meanNonZeroCounterexampleSol μ α ε t) z = 0 := by
  rw [partX_def]; simp [meanNonZeroCounterexampleSol_apply]

private theorem partXX_meanNonZeroCounterexampleSol (μ α ε t : ℝ) (z : ℝ × ℝ) :
    partXX (meanNonZeroCounterexampleSol μ α ε t) z = 0 := by
  rw [partXX_def, show partX (meanNonZeroCounterexampleSol μ α ε t) = fun _ ↦ 0 from
    funext (partX_meanNonZeroCounterexampleSol μ α ε t), partX_zero]

private theorem nonlocalT_meanNonZeroCounterexampleSol (μ α ε t : ℝ) (z : ℝ × ℝ) :
    nonlocalT (meanNonZeroCounterexampleSol μ α ε t) z = 0 := by
  rw [nonlocalT_def]; simp [partX_meanNonZeroCounterexampleSol]

private theorem partY_meanNonZeroCounterexampleSol (μ α ε t : ℝ) (z : ℝ × ℝ) :
    partY (meanNonZeroCounterexampleSol μ α ε t) z =
      ε * (π * Real.exp (-(π ^ 2 * μ - α) * t) * Real.cos (π * z.2) -
        9 * π * Real.exp (-(9 * π ^ 2 * μ - α) * t) * Real.cos (3 * π * z.2)) := by
  have h := (((hasDerivAt_sin_mul π z.2).const_mul (Real.exp (-(π ^ 2 * μ - α) * t))).fun_sub
    ((hasDerivAt_sin_mul (3 * π) z.2).const_mul
      (3 * Real.exp (-(9 * π ^ 2 * μ - α) * t)))).const_mul ε
  rw [partY_def]; change deriv (fun y : ℝ ↦ meanNonZeroCounterexampleSol μ α ε t (z.1, y)) z.2 = _
  simp_rw [meanNonZeroCounterexampleSol_apply]; rw [h.deriv]; ring

private theorem partXY_meanNonZeroCounterexampleSol (μ α ε t : ℝ) (z : ℝ × ℝ) :
    partXY (meanNonZeroCounterexampleSol μ α ε t) z = 0 := by
  rw [partXY_def, partX_def,
    show (fun x : ℝ ↦ partY (meanNonZeroCounterexampleSol μ α ε t) (x, z.2)) =
      fun _ ↦ partY (meanNonZeroCounterexampleSol μ α ε t) (0, z.2) from
      funext fun _ ↦ by simp [partY_meanNonZeroCounterexampleSol], deriv_const]

private theorem partYY_meanNonZeroCounterexampleSol (μ α ε t : ℝ) (z : ℝ × ℝ) :
    partYY (meanNonZeroCounterexampleSol μ α ε t) z =
      ε * (-(π ^ 2) * Real.exp (-(π ^ 2 * μ - α) * t) * Real.sin (π * z.2) +
        27 * π ^ 2 * Real.exp (-(9 * π ^ 2 * μ - α) * t) * Real.sin (3 * π * z.2)) := by
  have h := (((hasDerivAt_cos_mul π z.2).const_mul
      (π * Real.exp (-(π ^ 2 * μ - α) * t))).fun_sub
    ((hasDerivAt_cos_mul (3 * π) z.2).const_mul
      (9 * π * Real.exp (-(9 * π ^ 2 * μ - α) * t)))).const_mul ε
  rw [partYY_def, partY_def]; simp_rw [partY_meanNonZeroCounterexampleSol]; rw [h.deriv]; ring

private theorem partT_meanNonZeroCounterexampleSol (μ α ε t : ℝ) (z : ℝ × ℝ) :
    partT (meanNonZeroCounterexampleSol μ α ε) t z =
      ε * (-(π ^ 2 * μ - α) * Real.exp (-(π ^ 2 * μ - α) * t) * Real.sin (π * z.2) +
        3 * (9 * π ^ 2 * μ - α) * Real.exp (-(9 * π ^ 2 * μ - α) * t) *
          Real.sin (3 * π * z.2)) := by
  have h := (((hasDerivAt_exp_mul (-(π ^ 2 * μ - α)) t).mul_const (Real.sin (π * z.2))).fun_sub
    (((hasDerivAt_exp_mul (-(9 * π ^ 2 * μ - α)) t).const_mul 3).mul_const
      (Real.sin (3 * π * z.2)))).const_mul ε
  rw [partT_def]; change deriv (fun s : ℝ ↦ meanNonZeroCounterexampleSol μ α ε s z) t = _
  simp_rw [meanNonZeroCounterexampleSol_apply]; rw [h.deriv]; ring

/-- `meanNonZeroCounterexampleSol μ α ε` is a global classical solution of
`IsAtmosphericWaveSolution μ α β` for all parameters `μ α β ε : ℝ`. -/
theorem meanNonZeroCounterexampleSol_isAtmosphericWaveSolution (μ α β ε : ℝ) :
    IsAtmosphericWaveSolution μ α β (meanNonZeroCounterexampleSol μ α ε 0)
      (meanNonZeroCounterexampleSol μ α ε) :=
  { init := fun _ ↦ rfl
    xPeriodic := fun t _ ↦ by rw [isXPeriodic_iff]; intro x y; rfl
    dirichletBC := fun t _ ↦ by
      rw [hasChannelDirichletBC_iff]; intro x
      refine ⟨by simp [meanNonZeroCounterexampleSol_apply], ?_⟩
      rw [meanNonZeroCounterexampleSol_apply,
        show 3 * π * (1 : ℝ) = ((3 : ℕ) : ℝ) * π by push_cast; ring, Real.sin_nat_mul_pi]; simp
    spatialSmooth := fun t _ ↦ by rw [meanNonZeroCounterexampleSol_def]; fun_prop
    timeDifferentiable := fun z t _ ↦ by rw [meanNonZeroCounterexampleSol_def]; fun_prop
    continuous_partT := by simp_rw [partT_meanNonZeroCounterexampleSol]; fun_prop
    pde := fun t _ z _ ↦ by
      rw [partT_meanNonZeroCounterexampleSol, partX_meanNonZeroCounterexampleSol,
        nonlocalT_meanNonZeroCounterexampleSol, laplacian2D_def,
        partXX_meanNonZeroCounterexampleSol, partYY_meanNonZeroCounterexampleSol,
        meanNonZeroCounterexampleSol_apply]; ring }

/-- Joint $C^3$ spacetime smoothness of `meanNonZeroCounterexampleSol μ α ε`. -/
theorem meanNonZeroCounterexampleSol_jointSmooth (μ α ε : ℝ) :
    ContDiff ℝ 3 (Function.uncurry (meanNonZeroCounterexampleSol μ α ε)) := by
  change ContDiff ℝ 3 fun p : ℝ × (ℝ × ℝ) ↦
    ε * (Real.exp (-(π ^ 2 * μ - α) * p.1) * Real.sin (π * p.2.2) -
      3 * Real.exp (-(9 * π ^ 2 * μ - α) * p.1) * Real.sin (3 * π * p.2.2))
  fun_prop

/-- Exact spatial integral formula for `meanNonZeroCounterexampleSol μ α ε t`. -/
theorem channelIntegral_meanNonZeroCounterexampleSol_eq (μ α ε t : ℝ) :
    channelIntegral (meanNonZeroCounterexampleSol μ α ε t) =
      4 * ε * (Real.exp (-(π ^ 2 * μ - α) * t) - Real.exp (-(9 * π ^ 2 * μ - α) * t)) := by
  let a : ℝ := Real.exp (-(π ^ 2 * μ - α) * t); let b : ℝ := Real.exp (-(9 * π ^ 2 * μ - α) * t)
  rw [channelIntegral_eq_two_pi_mul (c := ε * (a * (2 / π) - 3 * b * (2 / (3 * π)))) fun x ↦ by
    rw [show (fun y : ℝ ↦ meanNonZeroCounterexampleSol μ α ε t (x, y)) = fun y ↦ ε *
        (a * Real.sin (π * y) + (-(3 * b)) * Real.sin (3 * π * y)) from funext fun y ↦ by
        rw [meanNonZeroCounterexampleSol_apply]; dsimp only [a, b]; ring,
      intervalIntegral.integral_const_mul, integral_const_mul_add_const_mul a (-(3 * b))
        (by fun_prop) (by fun_prop), integral_sin_pi_one, integral_sin_three_pi_one]; ring]
  have hpi : π ≠ 0 := pi_ne_zero; dsimp [a, b]; field_simp; ring

/-- `meanNonZeroCounterexampleSol μ α ε 0` has zero spatial mean on $\Omega$. -/
theorem hasZeroMean_meanNonZeroCounterexampleSol_zero (μ α ε : ℝ) :
    HasZeroMean (meanNonZeroCounterexampleSol μ α ε 0) := by
  rw [hasZeroMean_iff, channelIntegral_meanNonZeroCounterexampleSol_eq]; simp

/-- The spatial integral of $\Delta u_0$ for `meanNonZeroCounterexampleSol μ α ε 0` equals
$32\pi^2 \varepsilon$, which is nonzero whenever $\varepsilon \ne 0$. -/
theorem channelIntegral_laplacian2D_meanNonZeroCounterexampleSol_zero (μ α ε : ℝ) :
    channelIntegral (laplacian2D (meanNonZeroCounterexampleSol μ α ε 0)) = 32 * π ^ 2 * ε := by
  rw [channelIntegral_eq_two_pi_mul
      (c := ε * (-(π ^ 2) * (2 / π) + 27 * π ^ 2 * (2 / (3 * π)))) fun x ↦ by
    rw [show (fun y : ℝ ↦ laplacian2D (meanNonZeroCounterexampleSol μ α ε 0) (x, y)) =
        fun y ↦ ε * ((-(π ^ 2)) * Real.sin (π * y) + (27 * π ^ 2) * Real.sin (3 * π * y)) from
        funext fun y ↦ by rw [laplacian2D_def, partXX_meanNonZeroCounterexampleSol,
          partYY_meanNonZeroCounterexampleSol]; simp,
      intervalIntegral.integral_const_mul, integral_const_mul_add_const_mul (-(π ^ 2)) (27 * π ^ 2)
        (by fun_prop) (by fun_prop), integral_sin_pi_one, integral_sin_three_pi_one]]
  have hpi : π ≠ 0 := pi_ne_zero; field_simp; ring

private theorem abs_meanNonZeroCounterexampleSol_le {μ α ε t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    (z : ℝ × ℝ) :
    |meanNonZeroCounterexampleSol μ α ε t z| ≤ 4 * |ε| * Real.exp (-(π ^ 2 * μ - α) * t) := by
  have hbd := abs_exp_sub_le 1 3 (r₁ := π ^ 2 * μ - α) (r₂ := 9 * π ^ 2 * μ - α)
    (by linarith [mul_pos (sq_pos_of_pos pi_pos) hμ]) ht (Real.abs_sin_le_one (π * z.2))
    (Real.abs_sin_le_one (3 * π * z.2))
  rw [abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 3), one_mul] at hbd
  rw [meanNonZeroCounterexampleSol_apply, abs_mul]
  exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg ε)).trans_eq (by ring)

private theorem abs_partY_meanNonZeroCounterexampleSol_le {μ α ε t : ℝ} (hμ : 0 < μ) (ht : 0 ≤ t)
    (z : ℝ × ℝ) :
    |partY (meanNonZeroCounterexampleSol μ α ε t) z| ≤
      10 * π * |ε| * Real.exp (-(π ^ 2 * μ - α) * t) := by
  have hbd := abs_exp_sub_le π (9 * π) (r₁ := π ^ 2 * μ - α) (r₂ := 9 * π ^ 2 * μ - α)
    (by linarith [mul_pos (sq_pos_of_pos pi_pos) hμ]) ht (Real.abs_cos_le_one (π * z.2))
    (Real.abs_cos_le_one (3 * π * z.2))
  rw [abs_of_pos pi_pos, abs_of_pos (by positivity : 0 < 9 * π)] at hbd
  rw [partY_meanNonZeroCounterexampleSol, abs_mul]
  exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg ε)).trans_eq (by ring)

private theorem meanNonZeroCounterexampleSol_hasGlobalH1L2H2Regularity (μ α ε : ℝ)
    (hμ : 0 < μ) (_hα : α ≤ 0) :
    HasGlobalH1L2H2Regularity (meanNonZeroCounterexampleSol μ α ε) := by
  let r : ℝ := π ^ 2 * μ - α
  have hr : 0 < r := by dsimp [r]; linarith [mul_pos (sq_pos_of_pos pi_pos) hμ]
  have hrr : r ≤ 9 * π ^ 2 * μ - α := by dsimp [r]; linarith [mul_pos (sq_pos_of_pos pi_pos) hμ]
  refine hasGlobalH1L2H2Regularity_of_exp_decay (4 * |ε|) (10 * π * |ε|) (28 * π ^ 2 * |ε|) r hr
    (fun t ↦ ((meanNonZeroCounterexampleSol_jointSmooth μ α ε).comp
      (contDiff_const.prodMk contDiff_id)).of_le (by norm_num))
    (meanNonZeroCounterexampleSol_jointSmooth μ α ε).continuous
    (by simp_rw [partY_meanNonZeroCounterexampleSol]; fun_prop)
    (by simp_rw [partYY_meanNonZeroCounterexampleSol]; fun_prop)
    (partX_meanNonZeroCounterexampleSol μ α ε) (partXX_meanNonZeroCounterexampleSol μ α ε)
    (partXY_meanNonZeroCounterexampleSol μ α ε)
    (fun ht z ↦ abs_meanNonZeroCounterexampleSol_le hμ ht z)
    (fun ht z ↦ abs_partY_meanNonZeroCounterexampleSol_le hμ ht z) fun {t} ht z ↦ by
      rw [partYY_meanNonZeroCounterexampleSol, abs_mul]
      have hbd := abs_exp_combo_le (a := -(π ^ 2)) (b := 27 * π ^ 2) hrr ht
        (Real.abs_sin_le_one (π * z.2)) (Real.abs_sin_le_one (3 * π * z.2))
      rw [abs_neg, abs_of_pos (sq_pos_of_pos pi_pos),
        abs_of_pos (by positivity : 0 < 27 * π ^ 2)] at hbd
      exact (mul_le_mul_of_nonneg_left hbd (abs_nonneg _)).trans_eq (by ring)

/-- **Refutation of mean-zero conservation and $m(t) < 0$**: for all $\mu > 0$, $\alpha \le 0$,
$\beta \in \mathbb{R}$, and $\delta > 0$, there exists an arbitrarily small $C^3$ global classical
solution $u$ with `HasGlobalH1L2H2Regularity u` and `HasZeroMean u₀` such that
$\int_\Omega \Delta u_0 \ne 0$, $\neg\mathrm{HasZeroMean}(u(t))$ for all $t > 0$, and
$m(t) = 0$ for all sufficiently large $t$. -/
theorem mean_zero_conservation_refuted (μ α β δ : ℝ) (hμ : 0 < μ) (hα : α ≤ 0) (hδ : 0 < δ) :
    ∃ (u₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ × ℝ → ℝ),
      IsAtmosphericWaveSolution μ α β u₀ u ∧ ContDiff ℝ 3 (Function.uncurry u) ∧
      HasGlobalH1L2H2Regularity u ∧ HasZeroMean u₀ ∧ linfNorm u₀ < δ ∧ h1NormSq u₀ < δ ∧
      channelIntegral (laplacian2D u₀) ≠ 0 ∧ (∀ t > 0, ¬ HasZeroMean (u t)) ∧
      (∃ T₀ > 0, ∀ t ≥ T₀, spatialMin u t = 0 ∧ ¬ (spatialMin u t < 0)) := by
  let A : ℝ := 2 * π * (4 ^ 2 + 0 ^ 2 + (10 * π) ^ 2); let K : ℝ := A + 4
  have hK : 0 < K := by positivity
  let ε : ℝ := min (δ / (2 * K)) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  let u := meanNonZeroCounterexampleSol μ α ε; let u₀ := u 0
  have hu0_bd : ∀ z ∈ closedChannelDomain, |u₀ z| ≤ 4 * ε := fun z _ ↦ by
    have h := abs_meanNonZeroCounterexampleSol_le (μ := μ) (α := α) (ε := ε) hμ le_rfl z
    rwa [mul_zero, Real.exp_zero, mul_one, abs_of_pos hε_pos] at h
  have hsol := meanNonZeroCounterexampleSol_isAtmosphericWaveSolution μ α β ε
  refine ⟨u₀, u, hsol, meanNonZeroCounterexampleSol_jointSmooth μ α ε,
    meanNonZeroCounterexampleSol_hasGlobalH1L2H2Regularity μ α ε hμ hα,
    hasZeroMean_meanNonZeroCounterexampleSol_zero μ α ε,
    (linfNorm_le_of_abs_le hu0_bd).trans_lt (scaled_lt_delta 4 K ε δ
      (by dsimp [K]; linarith [show 0 ≤ A by positivity]) hK hε_pos (min_le_left _ _)),
    h1NormSq_lt_of_bounds ((hsol.spatialSmooth 0 le_rfl).of_le (by norm_num))
      4 0 (10 * π) K ε δ (by dsimp [K, A]; linarith) hK hε_pos (min_le_right _ _)
      (min_le_left _ _) hu0_bd
      (fun z _ ↦ by rw [partX_meanNonZeroCounterexampleSol, abs_zero, zero_mul])
      (fun z _ ↦ by
        have h := abs_partY_meanNonZeroCounterexampleSol_le (μ := μ) (α := α) (ε := ε) hμ le_rfl z
        rwa [mul_zero, Real.exp_zero, mul_one, abs_of_pos hε_pos] at h), ?_, ?_, ?_⟩
  · rw [show u₀ = meanNonZeroCounterexampleSol μ α ε 0 from rfl,
      channelIntegral_laplacian2D_meanNonZeroCounterexampleSol_zero]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 pi_ne_zero)) hε_pos.ne'
  · intro t ht hzm; rw [hasZeroMean_iff, channelIntegral_meanNonZeroCounterexampleSol_eq] at hzm
    have hexp := Real.exp_lt_exp.mpr (by nlinarith [mul_pos (sq_pos_of_pos pi_pos) hμ] :
      -(9 * π ^ 2 * μ - α) * t < -(π ^ 2 * μ - α) * t)
    nlinarith
  · let T₀ : ℝ := Real.log 9 / (8 * π ^ 2 * μ); have hden : 0 < 8 * π ^ 2 * μ := by positivity
    refine ⟨T₀, div_pos (Real.log_pos (by norm_num)) hden, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (div_pos (Real.log_pos (by norm_num)) hden).le.trans ht
    have hnonneg : ∀ z ∈ closedChannelDomain, 0 ≤ u t z := fun z hz ↦ by
      rw [mem_closedChannelDomain_iff] at hz
      have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hz.2.1)
        (by nlinarith [pi_pos, hz.2.2])
      have hexp9 : 9 * Real.exp (-(8 * π ^ 2 * μ) * t) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left ht hden.le; rw [mul_div_cancel₀ _ hden.ne'] at hmul
        have hle := Real.exp_le_exp.mpr (by linarith : -(8 * π ^ 2 * μ) * t ≤ -Real.log 9)
        rw [Real.exp_neg, Real.exp_log (by norm_num)] at hle; linarith
      have hfac : u t z = ε * Real.exp (-(π ^ 2 * μ - α) * t) * Real.sin (π * z.2) *
          ((1 - 9 * Real.exp (-(8 * π ^ 2 * μ) * t)) +
            12 * Real.exp (-(8 * π ^ 2 * μ) * t) * Real.sin (π * z.2) ^ 2) := by
        have hexp : Real.exp (-(9 * π ^ 2 * μ - α) * t) =
            Real.exp (-(π ^ 2 * μ - α) * t) * Real.exp (-(8 * π ^ 2 * μ) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp [u]; rw [meanNonZeroCounterexampleSol_apply,
          show 3 * π * z.2 = 3 * (π * z.2) by ring, Real.sin_three_mul, hexp]; ring
      rw [hfac]
      exact mul_nonneg (by positivity) (add_nonneg (sub_nonneg.mpr hexp9) (by positivity))
    have hmin_eq : spatialMin u t = 0 := le_antisymm
      (spatialMin_nonpos_of_dirichletBC t (hsol.dirichletBC t ht0)
        (hsol.spatialSmooth t ht0).continuous.continuousOn)
      (by rw [spatialMin_def]; refine le_csInf (closedChannelDomain_nonempty.image (u t)) ?_
          rintro _ ⟨z, hz, rfl⟩; exact hnonneg z hz)
    exact ⟨hmin_eq, by rw [hmin_eq]; exact lt_irrefl 0⟩

/-! ### Refutation 2: Failure of $L^\infty(\Omega)$ Contraction When $\beta \ne 0$ -/

/-- Smooth, horizontally $2\pi$-periodic, zero-mean initial datum satisfying full wall
compatibility ($\partial_{yy} u_0(x, 0) = \partial_{yy} u_0(x, 1) = Tu_0(x, 1) = 0$):
$$u_0(x, y) = \varepsilon \left(-\cos x \sin(2\pi y) +
\delta' \sin(k x) \sin^2(4\pi y) \sin(2\pi y)\right).$$ -/
noncomputable def thm1CounterexampleDatum (k : ℤ) (δ' ε : ℝ) (z : ℝ × ℝ) : ℝ :=
  ε * (-Real.cos z.1 * Real.sin (2 * π * z.2) +
    δ' * Real.sin ((k : ℝ) * z.1) * Real.sin (4 * π * z.2) ^ 2 * Real.sin (2 * π * z.2))

theorem thm1CounterexampleDatum_def (k : ℤ) (δ' ε : ℝ) :
    thm1CounterexampleDatum k δ' ε = fun z ↦
      ε * (-Real.cos z.1 * Real.sin (2 * π * z.2) +
        δ' * Real.sin ((k : ℝ) * z.1) * Real.sin (4 * π * z.2) ^ 2 *
          Real.sin (2 * π * z.2)) := by rfl

@[simp]
theorem thm1CounterexampleDatum_apply (k : ℤ) (δ' ε : ℝ) (z : ℝ × ℝ) :
    thm1CounterexampleDatum k δ' ε z =
      ε * (-Real.cos z.1 * Real.sin (2 * π * z.2) +
        δ' * Real.sin ((k : ℝ) * z.1) * Real.sin (4 * π * z.2) ^ 2 *
          Real.sin (2 * π * z.2)) := by rfl

/-- `thm1CounterexampleDatum k δ' ε` is $2\pi$-periodic in the horizontal coordinate $x$. -/
theorem isXPeriodic_thm1CounterexampleDatum (k : ℤ) (δ' ε : ℝ) :
    IsXPeriodic (thm1CounterexampleDatum k δ' ε) := by
  rw [isXPeriodic_iff]; intro x y; simp only [thm1CounterexampleDatum_apply, Real.cos_add_two_pi]
  rw [show (k : ℝ) * (x + 2 * π) = (k : ℝ) * x + (k : ℝ) * (2 * π) by ring,
    Real.sin_add_int_mul_two_pi]

/-- `thm1CounterexampleDatum k δ' ε` satisfies homogeneous Dirichlet boundary conditions on
$\partial \Omega$. -/
theorem hasChannelDirichletBC_thm1CounterexampleDatum (k : ℤ) (δ' ε : ℝ) :
    HasChannelDirichletBC (thm1CounterexampleDatum k δ' ε) := by
  rw [hasChannelDirichletBC_iff]; intro x
  refine ⟨by simp [thm1CounterexampleDatum_apply], ?_⟩
  simp [thm1CounterexampleDatum_apply, show 2 * π * (1 : ℝ) = ((2 : ℕ) : ℝ) * π by
    push_cast; ring, show 4 * π * (1 : ℝ) = ((4 : ℕ) : ℝ) * π by push_cast; ring]

/-- `thm1CounterexampleDatum k δ' ε` has zero spatial mean on $\Omega$. -/
theorem hasZeroMean_thm1CounterexampleDatum (k : ℤ) (δ' ε : ℝ) :
    HasZeroMean (thm1CounterexampleDatum k δ' ε) := by
  rw [hasZeroMean_iff]; refine (channelIntegral_eq_two_pi_mul fun x ↦ ?_).trans (mul_zero _)
  rw [show (fun y : ℝ ↦ thm1CounterexampleDatum k δ' ε (x, y)) = fun y ↦ ε * ((-Real.cos x) *
      Real.sin (2 * π * y) + (δ' * Real.sin ((k : ℝ) * x)) * (Real.sin (4 * π * y) ^ 2 *
        Real.sin (2 * π * y))) from
      funext fun y ↦ by simp only [thm1CounterexampleDatum_apply]; ring,
    intervalIntegral.integral_const_mul, integral_const_mul_add_const_mul (-Real.cos x)
      (δ' * Real.sin ((k : ℝ) * x)) (by fun_prop) (by fun_prop),
    integral_sin_two_pi_one, integral_sin_four_pi_sq_mul_sin_two_pi_one]; ring

/-- `thm1CounterexampleDatum k δ' ε` is $C^3$-smooth on $\mathbb{R}^2$. -/
theorem contDiff_thm1CounterexampleDatum (k : ℤ) (δ' ε : ℝ) :
    ContDiff ℝ 3 (thm1CounterexampleDatum k δ' ε) := by
  rw [thm1CounterexampleDatum_def]; fun_prop

private theorem partX_thm1CounterexampleDatum (k : ℤ) (δ' ε : ℝ) (z : ℝ × ℝ) :
    partX (thm1CounterexampleDatum k δ' ε) z =
      ε * (Real.sin z.1 * Real.sin (2 * π * z.2) +
        δ' * (k : ℝ) * Real.cos ((k : ℝ) * z.1) * Real.sin (4 * π * z.2) ^ 2 *
          Real.sin (2 * π * z.2)) := by
  rw [partX_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ -Real.cos x * Real.sin (2 * π * z.2))
      (Real.sin z.1 * Real.sin (2 * π * z.2)) z.1 := by
    simpa using (Real.hasDerivAt_cos z.1).neg.mul_const (Real.sin (2 * π * z.2))
  have h2 := (((hasDerivAt_sin_mul (k : ℝ) z.1).const_mul δ').mul_const
    (Real.sin (4 * π * z.2) ^ 2)).mul_const (Real.sin (2 * π * z.2))
  change deriv (fun x : ℝ ↦ thm1CounterexampleDatum k δ' ε (x, z.2)) z.1 = _
  simp_rw [thm1CounterexampleDatum_apply]; rw [((h1.fun_add h2).const_mul ε).deriv]; ring

private theorem partY_thm1CounterexampleDatum (k : ℤ) (δ' ε : ℝ) (z : ℝ × ℝ) :
    partY (thm1CounterexampleDatum k δ' ε) z =
      ε * (-2 * π * Real.cos z.1 * Real.cos (2 * π * z.2) +
        δ' * Real.sin ((k : ℝ) * z.1) *
          (8 * π * Real.sin (4 * π * z.2) * Real.cos (4 * π * z.2) * Real.sin (2 * π * z.2) +
            2 * π * Real.sin (4 * π * z.2) ^ 2 * Real.cos (2 * π * z.2))) := by
  rw [partY_def]
  have h1 := (hasDerivAt_sin_mul (2 * π) z.2).const_mul (-Real.cos z.1)
  have h2 := ((hasDerivAt_sin_sq_mul (4 * π) z.2).fun_mul
    (hasDerivAt_sin_mul (2 * π) z.2)).const_mul (δ' * Real.sin ((k : ℝ) * z.1))
  rw [show (fun y : ℝ ↦ thm1CounterexampleDatum k δ' ε (z.1, y)) = fun y ↦ ε * (-Real.cos z.1 *
      Real.sin (2 * π * y) + (δ' * Real.sin ((k : ℝ) * z.1)) * (Real.sin (4 * π * y) ^ 2 *
        Real.sin (2 * π * y))) from
      funext fun y ↦ by simp only [thm1CounterexampleDatum_apply]; ring,
    ((h1.fun_add h2).const_mul ε).deriv]; ring

private theorem partYY_thm1CounterexampleDatum (k : ℤ) (δ' ε : ℝ) (z : ℝ × ℝ) :
    partYY (thm1CounterexampleDatum k δ' ε) z =
      ε * (4 * π ^ 2 * Real.cos z.1 * Real.sin (2 * π * z.2) +
        δ' * Real.sin ((k : ℝ) * z.1) *
          (32 * π ^ 2 * Real.cos (4 * π * z.2) ^ 2 * Real.sin (2 * π * z.2) -
            36 * π ^ 2 * Real.sin (4 * π * z.2) ^ 2 * Real.sin (2 * π * z.2) +
            32 * π ^ 2 * Real.sin (4 * π * z.2) * Real.cos (4 * π * z.2) *
              Real.cos (2 * π * z.2))) := by
  rw [partYY_def, partY_def]
  have ht1 := (hasDerivAt_cos_mul (2 * π) z.2).const_mul (-2 * π * Real.cos z.1)
  have ht2a := (((hasDerivAt_sin_mul (4 * π) z.2).fun_mul
    (hasDerivAt_cos_mul (4 * π) z.2)).fun_mul (hasDerivAt_sin_mul (2 * π) z.2)).const_mul (8 * π)
  have ht2b := ((hasDerivAt_sin_sq_mul (4 * π) z.2).fun_mul
    (hasDerivAt_cos_mul (2 * π) z.2)).const_mul (2 * π)
  rw [show (fun y : ℝ ↦ partY (thm1CounterexampleDatum k δ' ε) (z.1, y)) = fun y ↦ ε *
      (-2 * π * Real.cos z.1 * Real.cos (2 * π * y) + δ' * Real.sin ((k : ℝ) * z.1) *
        (8 * π * (Real.sin (4 * π * y) * Real.cos (4 * π * y) * Real.sin (2 * π * y)) +
          2 * π * (Real.sin (4 * π * y) ^ 2 * Real.cos (2 * π * y)))) from funext fun y ↦ by
      rw [partY_thm1CounterexampleDatum]; dsimp only; ring,
    ((ht1.fun_add ((ht2a.fun_add ht2b).const_mul (δ' * Real.sin ((k : ℝ) * z.1)))).const_mul
      ε).deriv]; ring

/-- `thm1CounterexampleDatum k δ' ε` satisfies $\partial_{yy} u_0(x, 0) = 0$ on the bottom
boundary. -/
theorem partYY_thm1CounterexampleDatum_at_zero (k : ℤ) (δ' ε x : ℝ) :
    partYY (thm1CounterexampleDatum k δ' ε) (x, 0) = 0 := by
  rw [partYY_thm1CounterexampleDatum]; simp

/-- `thm1CounterexampleDatum k δ' ε` satisfies $\partial_{yy} u_0(x, 1) = 0$ on the top
boundary. -/
theorem partYY_thm1CounterexampleDatum_at_one (k : ℤ) (δ' ε x : ℝ) :
    partYY (thm1CounterexampleDatum k δ' ε) (x, 1) = 0 := by
  rw [partYY_thm1CounterexampleDatum]; dsimp only
  rw [show 2 * π * (1 : ℝ) = ((2 : ℕ) : ℝ) * π by push_cast; ring,
    show 4 * π * (1 : ℝ) = ((4 : ℕ) : ℝ) * π by push_cast; ring,
    Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]; ring

/-- `thm1CounterexampleDatum k δ' ε` satisfies $Tu_0(x, 1) = 0$ on the top boundary. -/
theorem nonlocalT_thm1CounterexampleDatum_at_one (k : ℤ) (δ' ε x : ℝ) :
    nonlocalT (thm1CounterexampleDatum k δ' ε) (x, 1) = 0 := by
  rw [nonlocalT_def, show (fun ξ : ℝ ↦ partX (thm1CounterexampleDatum k δ' ε) (x, ξ)) = fun ξ ↦
      ε * ((Real.sin x) * Real.sin (2 * π * ξ) + (δ' * (k : ℝ) * Real.cos ((k : ℝ) * x)) *
        (Real.sin (4 * π * ξ) ^ 2 * Real.sin (2 * π * ξ))) from funext fun ξ ↦ by
      rw [partX_thm1CounterexampleDatum]; dsimp only; ring,
    intervalIntegral.integral_const_mul, integral_const_mul_add_const_mul (Real.sin x)
      (δ' * (k : ℝ) * Real.cos ((k : ℝ) * x)) (by fun_prop) (by fun_prop),
    integral_sin_two_pi_one, integral_sin_four_pi_sq_mul_sin_two_pi_one]; ring

/-- At $(\pi, 1/4)$, `thm1CounterexampleDatum (2 * m) δ' ε` equals $\varepsilon$. -/
theorem thm1CounterexampleDatum_at_maxPoint (m : ℤ) (δ' ε : ℝ) :
    thm1CounterexampleDatum (2 * m) δ' ε (π, (1 / 4 : ℝ)) = ε := by
  rw [thm1CounterexampleDatum_apply]; dsimp only
  rw [Real.cos_pi, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, Real.sin_pi_div_two,
    Real.sin_int_mul_pi (2 * m)]; ring

/-- For $|\delta'| \le 1/8$ and $\varepsilon \ge 0$, $|u_0(z)| \le \varepsilon$ everywhere on
$\mathbb{R}^2$. -/
theorem abs_thm1CounterexampleDatum_le (k : ℤ) {δ' ε : ℝ} (hδ' : |δ'| ≤ 1 / 8)
    (hε : 0 ≤ ε) (z : ℝ × ℝ) : |thm1CounterexampleDatum k δ' ε z| ≤ ε := by
  let t : ℝ := |Real.sin (2 * π * z.2)|
  have ht0 : 0 ≤ t := abs_nonneg _; have ht1 : t ≤ 1 := Real.abs_sin_le_one _
  have ht2 : t ^ 2 = Real.sin (2 * π * z.2) ^ 2 := sq_abs _
  have hc2 : Real.cos (2 * π * z.2) ^ 2 = 1 - t ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * π * z.2), ht2]
  have hsin4 : Real.sin (4 * π * z.2) ^ 2 = 4 * t ^ 2 * (1 - t ^ 2) := by
    rw [show 4 * π * z.2 = 2 * (2 * π * z.2) by ring, Real.sin_two_mul, mul_pow, mul_pow,
      show (2 : ℝ) ^ 2 = 4 by norm_num, ← ht2, hc2]
  have hpoly : 0 ≤ (1 - t) * (1 - t ^ 3 * (1 + t) / 2) :=
    mul_nonneg (sub_nonneg.mpr ht1) (by have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ ht0 ht1; nlinarith)
  have hterm1 : |-Real.cos z.1 * Real.sin (2 * π * z.2)| ≤ t := by
    rw [abs_mul, abs_neg]; simpa [t] using mul_le_of_le_one_left ht0 (Real.abs_cos_le_one z.1)
  have hterm2 : |δ' * Real.sin ((k : ℝ) * z.1) * Real.sin (4 * π * z.2) ^ 2 *
      Real.sin (2 * π * z.2)| ≤ (1 / 2 : ℝ) * t ^ 3 * (1 - t ^ 2) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (4 * π * z.2))), hsin4]
    have h3 : |δ'| * |Real.sin ((k : ℝ) * z.1)| ≤ 1 / 8 :=
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hδ'
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h3 (by nlinarith)) ht0).trans_eq (by ring)
  rw [thm1CounterexampleDatum_apply, abs_mul, abs_of_nonneg hε]
  exact mul_le_of_le_one_right hε ((abs_add_le _ _).trans (by linarith))

/-- For $|\delta'| \le 1/8$ and $\varepsilon \ge 0$, `thm1CounterexampleDatum (2 * m) δ' ε` attains
its global maximum $\varepsilon$ on $\overline{\Omega}$ at the interior point $(\pi, 1/4)$. -/
theorem thm1CounterexampleDatum_isMaxOn (m : ℤ) {δ' ε : ℝ} (hδ' : |δ'| ≤ 1 / 8)
    (hε : 0 ≤ ε) :
    IsMaxOn (thm1CounterexampleDatum (2 * m) δ' ε) closedChannelDomain (π, (1 / 4 : ℝ)) := by
  intro z _; rw [thm1CounterexampleDatum_at_maxPoint]
  exact (le_abs_self _).trans (abs_thm1CounterexampleDatum_le (2 * m) hδ' hε z)

/-- For $|\delta'| \le 1/8$ and $\varepsilon \ge 0$, the $L^\infty(\Omega)$ norm of
`thm1CounterexampleDatum (2 * m) δ' ε` equals $\varepsilon$. -/
theorem linfNorm_thm1CounterexampleDatum (m : ℤ) {δ' ε : ℝ} (hδ' : |δ'| ≤ 1 / 8)
    (hε : 0 ≤ ε) : linfNorm (thm1CounterexampleDatum (2 * m) δ' ε) = ε :=
  linfNorm_eq_of_at_quarterPoint (contDiff_thm1CounterexampleDatum (2 * m) δ' ε).continuous
    hε (thm1CounterexampleDatum_at_maxPoint m δ' ε)
    fun z _ ↦ abs_thm1CounterexampleDatum_le _ hδ' hε z

/-- At $(\pi, 1/4)$, the Laplacian of `thm1CounterexampleDatum k δ' ε` equals
$-\varepsilon (1 + 4\pi^2)$. -/
theorem laplacian2D_thm1CounterexampleDatum_at_maxPoint (k : ℤ) (δ' ε : ℝ) :
    laplacian2D (thm1CounterexampleDatum k δ' ε) (π, (1 / 4 : ℝ)) = -ε * (1 + 4 * π ^ 2) := by
  rw [laplacian2D_def, partXX_def]
  have hxx : partX (partX (thm1CounterexampleDatum k δ' ε)) (π, (1 / 4 : ℝ)) = -ε := by
    rw [partX_def, show (fun x : ℝ ↦ partX (thm1CounterexampleDatum k δ' ε) (x, (1 / 4 : ℝ))) =
        fun x ↦ ε * Real.sin x from funext fun x ↦ by
      rw [partX_thm1CounterexampleDatum]; dsimp only
      rw [show 2 * π * (1 / 4 : ℝ) = π / 2 by ring, show 4 * π * (1 / 4 : ℝ) = π by ring,
        Real.sin_pi_div_two, Real.sin_pi]; ring,
      ((Real.hasDerivAt_sin π).const_mul ε).deriv, Real.cos_pi]; ring
  have hyy : partYY (thm1CounterexampleDatum k δ' ε) (π, (1 / 4 : ℝ)) = -(4 * π ^ 2 * ε) := by
    rw [partYY_thm1CounterexampleDatum]; dsimp only
    rw [Real.cos_pi, Real.sin_int_mul_pi k, show 2 * π * (1 / 4 : ℝ) = π / 2 by ring,
      show 4 * π * (1 / 4 : ℝ) = π by ring, Real.sin_pi_div_two, Real.sin_pi]; ring
  rw [hxx, hyy]; ring

/-- At $(\pi, 1/4)$, the nonlocal operator $Tu_0$ applied to
`thm1CounterexampleDatum (2 * m) δ' ε` equals $\varepsilon \delta' (2m) \frac{4}{15\pi}$. -/
theorem nonlocalT_thm1CounterexampleDatum_at_maxPoint (m : ℤ) (δ' ε : ℝ) :
    nonlocalT (thm1CounterexampleDatum (2 * m) δ' ε) (π, (1 / 4 : ℝ)) =
      ε * δ' * ((2 * m : ℝ) * (4 / (15 * π))) := by
  rw [nonlocalT_def, show (fun ξ : ℝ ↦ partX (thm1CounterexampleDatum (2 * m) δ' ε) (π, ξ)) =
      fun ξ ↦ (ε * δ' * ((2 * m : ℤ) : ℝ)) *
        (Real.sin (4 * π * ξ) ^ 2 * Real.sin (2 * π * ξ)) from funext fun ξ ↦ by
      rw [partX_thm1CounterexampleDatum]; dsimp only
      rw [Real.sin_pi, show Real.cos (((2 * m : ℤ) : ℝ) * π) = 1 by
        rw [show ((2 * m : ℤ) : ℝ) * π = (m : ℝ) * (2 * π) by push_cast; ring,
          Real.cos_int_mul_two_pi]]; ring,
    intervalIntegral.integral_const_mul, integral_sin_four_pi_sq_mul_sin_two_pi_quarter]
  push_cast; ring

private theorem abs_partX_thm1CounterexampleDatum_le (m : ℤ) (hm : (0 : ℝ) ≤ m) {δ' ε : ℝ}
    (hδ' : |δ'| ≤ 1 / 8) (hε : 0 ≤ ε) (z : ℝ × ℝ) :
    |partX (thm1CounterexampleDatum (2 * m) δ' ε) z| ≤ (1 + (m : ℝ) / 4) * ε := by
  have h1 : |Real.sin z.1 * Real.sin (2 * π * z.2)| ≤ 1 := by
    simpa using abs_mul_mul_le_of_le_one (a := 1) (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
  have h2 : |δ' * ((2 * m : ℤ) : ℝ) * Real.cos ((2 * m : ℤ) * z.1 : ℝ) *
      Real.sin (4 * π * z.2) ^ 2 * Real.sin (2 * π * z.2)| ≤ (m : ℝ) / 4 := by
    have hdm : |δ' * ((2 * m : ℤ) : ℝ)| ≤ (m : ℝ) / 4 := by
      rw [abs_mul, show ((2 * m : ℤ) : ℝ) = 2 * (m : ℝ) by push_cast; ring,
        abs_of_nonneg (mul_nonneg two_pos.le hm)]
      exact (mul_le_mul_of_nonneg_right hδ' (mul_nonneg two_pos.le hm)).trans_eq (by ring)
    exact ((abs_mul_le_of_le_one (Real.abs_sin_le_one _)).trans
      (abs_mul_mul_le_of_le_one (Real.abs_cos_le_one _) (abs_sin_sq_le_one _))).trans hdm
  rw [partX_thm1CounterexampleDatum, abs_mul, abs_of_nonneg hε]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hε).trans_eq
    (mul_comm _ _)

private theorem abs_partY_thm1CounterexampleDatum_le (k : ℤ) {δ' ε : ℝ} (hδ' : |δ'| ≤ 1 / 8)
    (hε : 0 ≤ ε) (z : ℝ × ℝ) :
    |partY (thm1CounterexampleDatum k δ' ε) z| ≤ (4 * π) * ε := by
  have h1 : |-2 * π * Real.cos z.1 * Real.cos (2 * π * z.2)| ≤ 2 * π :=
    (abs_mul_mul_le_of_le_one (a := -2 * π) (Real.abs_cos_le_one _)
      (Real.abs_cos_le_one _)).trans_eq (by rw [abs_of_neg (by linarith [pi_pos])]; ring)
  have ha : |8 * π * Real.sin (4 * π * z.2) * Real.cos (4 * π * z.2) * Real.sin (2 * π * z.2)| ≤
      8 * π :=
    ((abs_mul_le_of_le_one (Real.abs_sin_le_one _)).trans (abs_mul_mul_le_of_le_one
      (Real.abs_sin_le_one _) (Real.abs_cos_le_one _))).trans_eq (abs_of_pos (by positivity))
  have hb : |2 * π * Real.sin (4 * π * z.2) ^ 2 * Real.cos (2 * π * z.2)| ≤ 2 * π :=
    (abs_mul_mul_le_of_le_one (abs_sin_sq_le_one _) (Real.abs_cos_le_one _)).trans_eq
      (abs_of_pos (by positivity))
  have hsum : |8 * π * Real.sin (4 * π * z.2) * Real.cos (4 * π * z.2) * Real.sin (2 * π * z.2) +
      2 * π * Real.sin (4 * π * z.2) ^ 2 * Real.cos (2 * π * z.2)| ≤ 10 * π :=
    (abs_add_le _ _).trans ((add_le_add ha hb).trans_eq (by ring))
  have h2 : |δ' * Real.sin ((k : ℝ) * z.1) *
      (8 * π * Real.sin (4 * π * z.2) * Real.cos (4 * π * z.2) * Real.sin (2 * π * z.2) +
        2 * π * Real.sin (4 * π * z.2) ^ 2 * Real.cos (2 * π * z.2))| ≤ 2 * π := by
    rw [abs_mul, abs_mul]
    have hδs : |δ'| * |Real.sin ((k : ℝ) * z.1)| ≤ 1 / 8 :=
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hδ'
    exact (mul_le_mul hδs hsum (abs_nonneg _) (by norm_num)).trans (by linarith [pi_pos])
  rw [partY_thm1CounterexampleDatum, abs_mul, abs_of_nonneg hε]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hε).trans_eq
    (by ring)

/-- **Refutation of Theorem 1 Claim 1 ($L^\infty$ contraction) for $\beta \ne 0$**: for every
$\mu > 0$, $\alpha \le 0$, $\beta \ne 0$, and $\delta > 0$, there exists an arbitrarily small
smooth, periodic, zero-mean, fully wall-compatible initial datum $u_0$ whose classical evolution $u$
satisfies $\partial_t u(0, (\pi, 1/4)) > 0$ and $\|u_0\|_{L^\infty} < \|u(t)\|_{L^\infty}$ for some
$t > 0$. -/
theorem thm1_linf_decay_refuted (μ α β δ : ℝ) (_hμ : 0 < μ) (_hα : α ≤ 0) (hβ : β ≠ 0)
    (hδ : 0 < δ) :
    ∃ u₀ : ℝ × ℝ → ℝ,
      IsXPeriodic u₀ ∧ HasChannelDirichletBC u₀ ∧ HasZeroMean u₀ ∧ ContDiff ℝ 3 u₀ ∧
      (∀ x : ℝ, partYY u₀ (x, 0) = 0 ∧ partYY u₀ (x, 1) = 0 ∧ nonlocalT u₀ (x, 1) = 0) ∧
      0 < linfNorm u₀ ∧ linfNorm u₀ < δ ∧ h1NormSq u₀ < δ ∧
      ∀ u : ℝ → ℝ × ℝ → ℝ, IsAtmosphericWaveSolution μ α β u₀ u →
        0 < partT u 0 (π, (1 / 4 : ℝ)) ∧ ∃ t > 0, linfNorm u₀ < linfNorm (u t) := by
  let δ' : ℝ := if 0 < β then -(1 / 8 : ℝ) else (1 / 8 : ℝ)
  have hδ' : |δ'| ≤ 1 / 8 := by dsimp [δ']; split_ifs <;> norm_num
  have hnegβδ' : -(β * δ') = |β| / 8 := by
    dsimp [δ']; split_ifs with hpos
    · rw [abs_of_pos hpos]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hβ)]; ring
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((μ * (1 + 4 * π ^ 2) - α) * (15 * π) / |β|)
  let m : ℤ := ((m₀ + 1 : ℕ) : ℤ); have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by dsimp [m]; positivity
  have hdrift_pos : 0 < |β| * (m : ℝ) / (15 * π) - (μ * (1 + 4 * π ^ 2) - α) := by
    have hm_gt : (μ * (1 + 4 * π ^ 2) - α) * (15 * π) / |β| < (m : ℝ) :=
      lt_trans hm₀ (by dsimp [m]; push_cast; linarith)
    have hmul : (μ * (1 + 4 * π ^ 2) - α) * (15 * π) < |β| * (m : ℝ) := by
      linarith [(div_lt_iff₀ (abs_pos.mpr hβ)).mp hm_gt]
    linarith [(lt_div_iff₀ (by positivity : 0 < 15 * π)).mpr hmul]
  let A : ℝ := 2 * π * (1 ^ 2 + (1 + (m : ℝ) / 4) ^ 2 + (4 * π) ^ 2); let C : ℝ := A + 2
  have hC_pos : 0 < C := by positivity
  let ε : ℝ := min (δ / (2 * C)) (1 / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  let u₀ := thm1CounterexampleDatum (2 * m) δ' ε
  have hlinf_eq : linfNorm u₀ = ε := linfNorm_thm1CounterexampleDatum m hδ' hε_pos.le
  refine ⟨u₀, isXPeriodic_thm1CounterexampleDatum (2 * m) δ' ε,
    hasChannelDirichletBC_thm1CounterexampleDatum (2 * m) δ' ε,
    hasZeroMean_thm1CounterexampleDatum (2 * m) δ' ε, contDiff_thm1CounterexampleDatum (2 * m) δ' ε,
    fun x ↦ ⟨partYY_thm1CounterexampleDatum_at_zero (2 * m) δ' ε x,
      partYY_thm1CounterexampleDatum_at_one (2 * m) δ' ε x,
      nonlocalT_thm1CounterexampleDatum_at_one (2 * m) δ' ε x⟩,
    hlinf_eq ▸ hε_pos, ?_,
    h1NormSq_lt_of_bounds ((contDiff_thm1CounterexampleDatum (2 * m) δ' ε).of_le (by norm_num))
      1 (1 + (m : ℝ) / 4) (4 * π) C ε δ (by dsimp [C, A]; linarith)
      hC_pos hε_pos (min_le_right _ _) (min_le_left _ _)
      (fun z _ ↦ by simpa using abs_thm1CounterexampleDatum_le (2 * m) hδ' hε_pos.le z)
      (fun z _ ↦ abs_partX_thm1CounterexampleDatum_le m hm_nn hδ' hε_pos.le z)
      (fun z _ ↦ abs_partY_thm1CounterexampleDatum_le (2 * m) hδ' hε_pos.le z), ?_⟩
  · rw [hlinf_eq, ← one_mul ε]
    exact scaled_lt_delta 1 C ε δ (by dsimp [C]; linarith [show 0 ≤ A by positivity]) hC_pos
      hε_pos (min_le_left _ _)
  intro u hsol; let z₀ : ℝ × ℝ := (π, (1 / 4 : ℝ))
  have hz₀_cl : z₀ ∈ closedChannelDomain :=
    channelDomain_subset_closedChannelDomain quarterPoint_mem_channelDomain
  have hmax : ∀ z ∈ closedChannelDomain, u 0 z ≤ u 0 z₀ := fun z hz ↦ by
    rw [hsol.init z, hsol.init z₀]; exact thm1CounterexampleDatum_isMaxOn m hδ' hε_pos.le hz
  have hpde := hsol.pde 0 le_rfl z₀ hz₀_cl
  rw [partX_eq_zero_of_isMaxOn_channelDomain quarterPoint_mem_channelDomain hmax,
    partY_eq_zero_of_isMaxOn_channelDomain quarterPoint_mem_channelDomain hmax,
    mul_zero, mul_zero, add_zero, sub_zero, show u 0 = u₀ from funext hsol.init] at hpde
  dsimp [u₀, z₀] at hpde
  rw [laplacian2D_thm1CounterexampleDatum_at_maxPoint,
    thm1CounterexampleDatum_at_maxPoint, nonlocalT_thm1CounterexampleDatum_at_maxPoint] at hpde
  have hpt_pos : 0 < partT u 0 z₀ := by
    have hval : partT u 0 z₀ =
        ε * (|β| * (m : ℝ) / (15 * π) - (μ * (1 + 4 * π ^ 2) - α)) := by
      dsimp [z₀] at hpde ⊢; rw [hpde]
      have h1 : μ * (-ε * (1 + 4 * π ^ 2)) + α * ε -
          β * (ε * δ' * ((2 * m : ℝ) * (4 / (15 * π)))) =
          ε * (-(β * δ') * (2 * (m : ℝ) * (4 / (15 * π))) - (μ * (1 + 4 * π ^ 2) - α)) := by ring
      rw [h1, hnegβδ']; ring
    exact hval ▸ mul_pos hε_pos hdrift_pos
  have hd : HasDerivAt (fun s : ℝ ↦ u s z₀) (partT u 0 z₀) 0 := by
    rw [partT_def]; exact (hsol.timeDifferentiable z₀ 0 le_rfl).hasDerivAt
  have htend := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
  obtain ⟨t, ht_slope, ht_gt⟩ :=
    ((htend.eventually (Ioi_mem_nhds hpt_pos)).and self_mem_nhdsWithin).exists
  rw [slope_def_field, sub_zero] at ht_slope
  have hut_gt : u 0 z₀ < u t z₀ := by
    have hmul := mul_pos ht_slope ht_gt; rw [div_mul_cancel₀ _ ht_gt.ne'] at hmul; linarith
  exact ⟨hpt_pos, t, ht_gt, lt_of_lt_of_le
    (((hsol.init z₀).trans ((thm1CounterexampleDatum_at_maxPoint m δ' ε).trans hlinf_eq.symm)) ▸
      hut_gt) ((le_abs_self _).trans (abs_le_linfNorm hz₀_cl (isCompact_closedChannelDomain.image
      (hsol.spatialSmooth t ht_gt.le).continuous.abs).bddAbove))⟩

/-- **Literal refutation of Theorem 1 Claim 1 (`\label{thm1}`, `main.tex`:197–201)**: for every
$\mu > 0$, $\alpha \le 0$, $\beta \ne 0$, and $\delta > 0$, there exists an arbitrarily small
smooth, $2\pi$-periodic, Dirichlet-boundary, zero-mean initial datum $u_0$ for which no classical
solution $u$ can satisfy $\|u(t)\|_{L^\infty(\Omega)} \le \|u_0\|_{L^\infty(\Omega)}$ for all
$t \ge 0$. -/
theorem thm1_statement_refuted_of_beta_ne_zero (μ α β δ : ℝ) (hμ : 0 < μ) (hα : α ≤ 0)
    (hβ : β ≠ 0) (hδ : 0 < δ) :
    ∃ u₀ : ℝ × ℝ → ℝ,
      IsXPeriodic u₀ ∧ HasChannelDirichletBC u₀ ∧ HasZeroMean u₀ ∧ ContDiff ℝ 3 u₀ ∧
      0 < linfNorm u₀ ∧ linfNorm u₀ < δ ∧ h1NormSq u₀ < δ ∧
      ¬ ∃ u : ℝ → ℝ × ℝ → ℝ, IsAtmosphericWaveSolution μ α β u₀ u ∧
        ∀ t : ℝ, 0 ≤ t → linfNorm (u t) ≤ linfNorm u₀ := by
  obtain ⟨u₀, hper, hbc, hzm, hcd, _, hpos, hlinf, hh1, hfail⟩ :=
    thm1_linf_decay_refuted μ α β δ hμ hα hβ hδ
  refine ⟨u₀, hper, hbc, hzm, hcd, hpos, hlinf, hh1, ?_⟩
  rintro ⟨u, hsol, hdecay⟩
  obtain ⟨_, t, ht_pos, ht_gt⟩ := hfail u hsol
  exact not_lt_of_ge (hdecay t ht_pos.le) ht_gt

/-! ### Refutation 3: Failure of $\tilde{\mathcal{A}}^2$ Algebra Closure and Theorem 2 -/

/-- Single Fourier–sine mode supported at $k_0 \in \mathbb{Z} \times \mathbb{N}_+$ with complex
amplitude $c$. -/
noncomputable def singleMode (k₀ : ℤ × ℕ+) (c : ℂ) (k : ℤ × ℕ+) : ℂ := if k = k₀ then c else 0

theorem singleMode_def (k₀ : ℤ × ℕ+) (c : ℂ) :
    singleMode k₀ c = fun k ↦ if k = k₀ then c else 0 := by rfl

@[simp]
theorem singleMode_apply (k₀ : ℤ × ℕ+) (c : ℂ) (k : ℤ × ℕ+) :
    singleMode k₀ c k = if k = k₀ then c else 0 := by rfl

private theorem memWienerSpace_singleMode (s : ℕ) (k₀ : ℤ × ℕ+) (c : ℂ) :
    MemWienerSpace s (singleMode k₀ c) :=
  (memWienerSpace_iff).mpr <| summable_of_ne_finset_zero (s := ({k₀} : Finset _)) fun k hk ↦ by
    simp [singleMode_apply, Finset.notMem_singleton.mp hk]

private theorem wienerNorm_singleMode (s : ℕ) (k₀ : ℤ × ℕ+) (c : ℂ) :
    wienerNorm s (singleMode k₀ c) = wienerWeight s k₀ * ‖c‖ := by
  rw [wienerNorm_def, show (fun k : ℤ × ℕ+ ↦ wienerWeight s k * ‖singleMode k₀ c k‖) =
    fun k ↦ if k = k₀ then wienerWeight s k₀ * ‖c‖ else 0 from funext fun k ↦ by
      by_cases hk : k = k₀ <;> simp [hk, singleMode_apply], tsum_ite_eq]

private theorem fourierSineSeries_singleMode (k₀ : ℤ × ℕ+) (c : ℂ) (z : ℝ × ℝ) :
    fourierSineSeries (singleMode k₀ c) z = c * sineFourierBasis k₀ z := by
  rw [fourierSineSeries_def, show (fun k : ℤ × ℕ+ ↦ singleMode k₀ c k * sineFourierBasis k z) =
    fun k ↦ if k = k₀ then c * sineFourierBasis k₀ z else 0 from funext fun k ↦ by
      by_cases hk : k = k₀ <;> simp [hk, singleMode_apply], tsum_ite_eq]

/-- **Refutation of the Section 3 Banach algebra claim (`main.tex`:385)**: $\sin(\pi y)$ belongs to
$\tilde{\mathcal{A}}^s(\Omega)$ for every $s \in \mathbb{N}$, whereas $\sin^2(\pi y)$ does not
agree on $\Omega$ with any function in $\tilde{\mathcal{A}}^2(\Omega)$. -/
theorem wienerA2_banach_algebra_refuted :
    ∃ uhat : ℤ × ℕ+ → ℂ, (∀ s : ℕ, MemWienerSpace s uhat) ∧
      (∀ z : ℝ × ℝ, (fourierSineSeries uhat z).re = Real.sin (π * z.2)) ∧
      ¬ ∃ vhat : ℤ × ℕ+ → ℂ, MemWienerSpace 2 vhat ∧
        ∀ z ∈ channelDomain,
          (fourierSineSeries vhat z).re = ((fourierSineSeries uhat z).re) ^ 2 := by
  let uhat : ℤ × ℕ+ → ℂ := singleMode (0, (1 : ℕ+)) 1
  have huhat_re : ∀ z : ℝ × ℝ, (fourierSineSeries uhat z).re = Real.sin (π * z.2) := fun z ↦ by
    dsimp [uhat]; rw [fourierSineSeries_singleMode, sineFourierBasis_def, one_mul]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, PNat.val_ofNat,
      Nat.cast_one, Complex.ofReal_re]
  refine ⟨uhat, fun s ↦ memWienerSpace_singleMode s _ _, huhat_re, ?_⟩
  rintro ⟨vhat, hv2, hv_eq⟩
  let f : ℝ → ℝ := fun y ↦ (fourierSineSeries vhat (π, y)).re
  let g : ℝ → ℝ := fun y ↦ Real.sin (π * y) ^ 2
  have hf_cd : ContDiff ℝ 2 f :=
    (contDiff_re_fourierSineSeries_of_memWienerSpace hv2).comp (contDiff_const.prodMk contDiff_id)
  have hg_cd : ContDiff ℝ 2 g := by dsimp [g]; fun_prop
  have hfg_Ioo : ∀ y ∈ Ioo (0 : ℝ) 1, f y = g y := fun y hy ↦ by
    simpa [huhat_re] using hv_eq (π, y)
      ((mem_channelDomain_iff).mpr ⟨⟨pi_pos, by linarith [pi_pos]⟩, hy⟩)
  have hfg_d2 : ∀ y ∈ Ioo (0 : ℝ) 1, deriv (deriv f) y = deriv (deriv g) y := fun y hy ↦
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy.1 hy.2) fun y' hy' ↦
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hy'.1 hy'.2) hfg_Ioo).deriv_eq).deriv_eq
  have hd2_cont : ∀ {h : ℝ → ℝ}, ContDiff ℝ 2 h → Continuous (deriv (deriv h)) := fun hh ↦ by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hh.continuous_iteratedDeriv 2 (by norm_num)
  have heq_at_one := tendsto_nhds_unique ((hd2_cont hf_cd).continuousAt.continuousWithinAt.congr'
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one) hfg_d2))
    (hd2_cont hg_cd).continuousAt.continuousWithinAt
  have hf_at_one : deriv (deriv f) 1 = 0 := by
    simpa [partYY_def, partY_def, f] using partYY_re_fourierSineSeries_at_y_one_eq_zero hv2 π
  have hg_d1 : deriv g = fun y : ℝ ↦ π * Real.sin (2 * π * y) := funext fun y ↦ by
    rw [show g = fun t ↦ Real.sin (π * t) ^ 2 from rfl, (hasDerivAt_sin_sq_mul π y).deriv,
      show 2 * π * y = 2 * (π * y) by ring, Real.sin_two_mul]; ring
  have hg_at_one : deriv (deriv g) 1 = 2 * π ^ 2 := by
    rw [hg_d1, ((hasDerivAt_sin_mul (2 * π) 1).const_mul π).deriv, mul_one, Real.cos_two_pi]; ring
  rw [hf_at_one, hg_at_one] at heq_at_one; linarith [show 0 < 2 * π ^ 2 by positivity]

/-- **Refutation of the pointwise modal formula $\widehat{Tu}(n, m) = \frac{n}{m}\hat{u}(n, m)$**
(`main.tex`:391): for $\hat{u} = \delta_{(1, 1)} \in \bigcap_s \tilde{\mathcal{A}}^s(\Omega)$,
$T(\mathrm{Re}\,\mathcal{F}^{-1}\hat{u})(\pi / 2, 1) = -2 / \pi \ne 0$, whereas the Fourier–sine
series of `modalNonlocalT uhat` vanishes identically at $y = 1$. -/
theorem modalNonlocalT_pointwise_refuted :
    ∃ uhat : ℤ × ℕ+ → ℂ, (∀ s : ℕ, MemWienerSpace s uhat) ∧
      ∃ z ∈ closedChannelDomain,
        nonlocalT (fun w ↦ (fourierSineSeries uhat w).re) z ≠
          (fourierSineSeries (modalNonlocalT uhat) z).re := by
  let uhat : ℤ × ℕ+ → ℂ := singleMode (1, (1 : ℕ+)) 1
  have hu_eq : (fun w : ℝ × ℝ ↦ (fourierSineSeries uhat w).re) =
      fun w ↦ Real.cos w.1 * Real.sin (π * w.2) := funext fun w ↦ by
    have hsin1 : Real.sin (((1 : ℕ+) : ℕ) * π * w.2) = Real.sin (π * w.2) := by simp
    have hexp : Complex.I * ((1 : ℤ) : ℂ) * (w.1 : ℂ) = ((w.1 : ℝ) : ℂ) * Complex.I := by
      simp only [Int.cast_one, mul_one]; ring
    dsimp [uhat]; rw [fourierSineSeries_singleMode, sineFourierBasis_def, one_mul, hsin1, hexp,
      mul_comm (Complex.exp _) _, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
  have hpx : ∀ ξ : ℝ,
      partX (fun w ↦ (fourierSineSeries uhat w).re) (π / 2, ξ) = -Real.sin (π * ξ) := fun ξ ↦ by
    rw [hu_eq, partX_def, show (fun x : ℝ ↦ Real.cos x * Real.sin (π * ξ)) = fun x ↦
        Real.sin (π * ξ) * Real.cos x from funext fun x ↦ mul_comm _ _,
      ((Real.hasDerivAt_cos (π / 2)).const_mul (Real.sin (π * ξ))).deriv, Real.sin_pi_div_two]
    ring
  have hT : nonlocalT (fun w ↦ (fourierSineSeries uhat w).re) (π / 2, 1) = -(2 / π) := by
    rw [nonlocalT_def]; simp_rw [hpx]; rw [intervalIntegral.integral_neg, integral_sin_pi_one]
  have hmem_z : (π / 2, (1 : ℝ)) ∈ closedChannelDomain :=
    mem_closedChannelDomain_iff.mpr ⟨⟨by positivity, by linarith [pi_pos]⟩, ⟨zero_le_one, le_rfl⟩⟩
  refine ⟨uhat, fun s ↦ memWienerSpace_singleMode s _ _, (π / 2, 1), hmem_z, ?_⟩
  rw [hT, fourierSineSeries_at_y_one, Complex.zero_re]
  exact neg_ne_zero.mpr (div_ne_zero two_ne_zero pi_ne_zero)

private theorem boundary_pde_limit_eq_zero {μ α β : ℝ} {u : ℝ → ℝ × ℝ → ℝ} {t : ℝ}
    {uhat_t : ℤ × ℕ+ → ℂ} (hmem2 : MemWienerSpace 2 uhat_t)
    (hut : u t = fun z ↦ (fourierSineSeries uhat_t z).re)
    (hpde : ∀ y ∈ Ioo (0 : ℝ) 1, partT u t (π / 4, y) + u t (π / 4, y) * partX (u t) (π / 4, y) -
        nonlocalT (u t) (π / 4, y) * partY (u t) (π / 4, y) =
      μ * laplacian2D (u t) (π / 4, y) + α * u t (π / 4, y) - β * nonlocalT (u t) (π / 4, y))
    (ht_partT : Filter.Tendsto (fun y ↦ partT u t (π / 4, y)) (𝓝[<] 1) (𝓝 0)) :
    nonlocalT (u t) (π / 4, 1) * (β - partY (u t) (π / 4, 1)) = 0 := by
  let fk := u t; have hfk_eq : fk = fun z ↦ (fourierSineSeries uhat_t z).re := hut
  have hfk_cd : ContDiff ℝ 2 fk := hfk_eq ▸ contDiff_re_fourierSineSeries_of_memWienerSpace hmem2
  have hfkx_cont := (contDiff_partX_of_contDiff (n := 1) hfk_cd).continuous
  have hfk_top : fk (π / 4, 1) = 0 := by simp [fk, hfk_eq, fourierSineSeries_at_y_one]
  have hfk_lap_top : laplacian2D fk (π / 4, 1) = 0 := by
    have hpx : (fun x : ℝ ↦ partX fk (x, 1)) = fun _ ↦ 0 := funext fun x ↦ by
      rw [partX_def, show (fun s : ℝ ↦ fk (s, 1)) = fun _ ↦ 0 from
        funext fun s ↦ by simp [fk, hfk_eq, fourierSineSeries_at_y_one], deriv_const]
    rw [laplacian2D_def,
      show partXX fk (π / 4, 1) = 0 by rw [partXX_def, partX_def, hpx, deriv_const],
      show partYY fk (π / 4, 1) = 0 from
        hfk_eq ▸ partYY_re_fourierSineSeries_at_y_one_eq_zero hmem2 (π / 4), add_zero]
  have ht_fk := hfk_top ▸ tendsto_slice_nhdsLT hfk_cd.continuous (π / 4) 1
  have ht_fkT := tendsto_slice_nhdsLT (continuous_nonlocalT hfkx_cont) (π / 4) 1
  have hLHS : Filter.Tendsto
      (fun y ↦ partT u t (π / 4, y) + fk (π / 4, y) * partX fk (π / 4, y) -
        nonlocalT fk (π / 4, y) * partY fk (π / 4, y))
      (𝓝[<] 1) (𝓝 (-(nonlocalT fk (π / 4, 1) * partY fk (π / 4, 1)))) := by
    simpa using (ht_partT.add (ht_fk.mul (tendsto_slice_nhdsLT hfkx_cont (π / 4) 1))).sub
      (ht_fkT.mul (tendsto_slice_nhdsLT
        (contDiff_partY_of_contDiff (n := 1) hfk_cd).continuous (π / 4) 1))
  have hRHS : Filter.Tendsto
      (fun y ↦ μ * laplacian2D fk (π / 4, y) + α * fk (π / 4, y) - β * nonlocalT fk (π / 4, y))
      (𝓝[<] 1) (𝓝 (-(β * nonlocalT fk (π / 4, 1)))) := by
    have h := (((tendsto_const_nhds (x := μ)).mul (hfk_lap_top ▸
      tendsto_slice_nhdsLT (continuous_laplacian2D_of_contDiff2 hfk_cd) (π / 4) 1)).add
      ((tendsto_const_nhds (x := α)).mul ht_fk)).sub ((tendsto_const_nhds (x := β)).mul ht_fkT)
    rwa [mul_zero, mul_zero, add_zero, zero_sub] at h
  have heq := tendsto_nhds_unique
    (hLHS.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one) hpde)) hRHS
  change -(nonlocalT fk (π / 4, 1) * partY fk (π / 4, 1)) = -(β * nonlocalT fk (π / 4, 1)) at heq
  linarith

/-- **Refutation of Theorem 2 ($\tilde{\mathcal{A}}^2$ PDE compatibility)**: for every $\mu > 0$,
$\alpha \le 0$, $\beta \in \mathbb{R}$, and $\delta > 0$, there exists an arbitrarily small initial
datum $\hat{u}_0 \in \bigcap_s \tilde{\mathcal{A}}^s(\Omega)$ satisfying periodicity, Dirichlet
boundary conditions, and zero mean, such that no trajectory $\hat{u}(t)$ can simultaneously lie in
$\tilde{\mathcal{A}}^2(\Omega)$ along $t_k \to 0^+$, solve the interior PDE on $(0, 1)$, satisfy
$\partial_t u(t_k, (\pi/4, y)) \to 0$ as $y \to 1^-$, and converge in $C^0_t C^1_z$ at
$(\pi/4, 1)$ as $t_k \to 0^+$. -/
theorem thm2_wiener_a2_refuted (μ α β δ : ℝ) (_hμ : 0 < μ) (_hα : α ≤ 0) (hδ : 0 < δ) :
    ∃ uhat₀ : ℤ × ℕ+ → ℂ,
      let u₀ : ℝ × ℝ → ℝ := fun z ↦ (fourierSineSeries uhat₀ z).re
      (∀ s : ℕ, MemWienerSpace s uhat₀) ∧ wienerNorm 0 uhat₀ < δ ∧ h1NormSq u₀ < δ ∧
      IsXPeriodic u₀ ∧ HasChannelDirichletBC u₀ ∧ HasZeroMean u₀ ∧
      ¬ ∃ (uhat : ℝ → ℤ × ℕ+ → ℂ) (t_k : ℕ → ℝ),
        let u : ℝ → ℝ × ℝ → ℝ := fun t z ↦ (fourierSineSeries (uhat t) z).re
        (∀ k, 0 < t_k k) ∧ Filter.Tendsto t_k Filter.atTop (𝓝 0) ∧
        (∀ k, MemWienerSpace 2 (uhat (t_k k))) ∧
        (∀ k, ∀ y ∈ Ioo (0 : ℝ) 1,
          partT u (t_k k) (π / 4, y) + u (t_k k) (π / 4, y) * partX (u (t_k k)) (π / 4, y) -
              nonlocalT (u (t_k k)) (π / 4, y) * partY (u (t_k k)) (π / 4, y) =
            μ * laplacian2D (u (t_k k)) (π / 4, y) + α * u (t_k k) (π / 4, y) -
              β * nonlocalT (u (t_k k)) (π / 4, y)) ∧
        (∀ k, Filter.Tendsto (fun y ↦ partT u (t_k k) (π / 4, y)) (𝓝[<] 1) (𝓝 0)) ∧
        Filter.Tendsto (fun k ↦ nonlocalT (u (t_k k)) (π / 4, 1))
          Filter.atTop (𝓝 (nonlocalT u₀ (π / 4, 1))) ∧
        Filter.Tendsto (fun k ↦ partY (u (t_k k)) (π / 4, 1))
          Filter.atTop (𝓝 (partY u₀ (π / 4, 1))) := by
  let B₁ : ℝ := if β = 0 then 1 else |β| / (2 * π)
  have hB₁ : 0 < B₁ := by
    dsimp [B₁]; split_ifs with h0; exacts [one_pos, div_pos (abs_pos.mpr h0) (by positivity)]
  let A₁ : ℝ := 2 * π * (1 ^ 2 + 1 ^ 2 + π ^ 2); let C₁ : ℝ := A₁ + 4
  have hC₁ : 0 < C₁ := by positivity
  let ε : ℝ := min (min (δ / (2 * C₁)) (1 / 2)) B₁
  have hε_pos : 0 < ε := lt_min (lt_min (by positivity) (by norm_num)) hB₁
  have hε_δ : ε ≤ δ / (2 * C₁) := (min_le_left _ _).trans (min_le_left _ _)
  let k₁ : ℤ × ℕ+ := (1, 1); let k₂ : ℤ × ℕ+ := (-1, 1); have hk₁₂ : k₁ ≠ k₂ := by decide
  let c : ℂ := ((ε / 2 : ℝ) : ℂ)
  let uhat₀ : ℤ × ℕ+ → ℂ := fun k ↦ singleMode k₁ c k + singleMode k₂ c k
  let u₀ : ℝ × ℝ → ℝ := fun z ↦ (fourierSineSeries uhat₀ z).re
  have hsupp : ∀ k ∉ ({k₁, k₂} : Finset (ℤ × ℕ+)), uhat₀ k = 0 := fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [uhat₀, singleMode_apply, hk.1, hk.2]
  have hu₀_eq : ∀ z : ℝ × ℝ, u₀ z = ε * Real.cos z.1 * Real.sin (π * z.2) := fun z ↦ by
    have hfs :
        fourierSineSeries uhat₀ z = c * sineFourierBasis k₁ z + c * sineFourierBasis k₂ z := by
      rw [fourierSineSeries_def, tsum_eq_sum (s := ({k₁, k₂} : Finset _))
        (fun k hk ↦ by simp [hsupp k hk]), Finset.sum_pair hk₁₂]
      simp [uhat₀, singleMode_apply, hk₁₂, hk₁₂.symm]
    have hre : ∀ m : ℤ, (c * sineFourierBasis (m, 1) z).re =
        (ε / 2) * Real.cos ((m : ℝ) * z.1) * Real.sin (π * z.2) := fun m ↦ by
      have hsin1 : Real.sin (((1 : ℕ+) : ℕ) * π * z.2) = Real.sin (π * z.2) := by simp
      have hexp :
          Complex.I * (m : ℂ) * (z.1 : ℂ) = (((m : ℝ) * z.1 : ℝ) : ℂ) * Complex.I := by
        simp only [Complex.ofReal_mul, Complex.ofReal_intCast]; ring
      rw [sineFourierBasis_def, hsin1, hexp,
        show c * (Complex.exp ((((m : ℝ) * z.1 : ℝ) : ℂ) * Complex.I) *
          ((Real.sin (π * z.2) : ℝ) : ℂ)) = (((ε / 2) * Real.sin (π * z.2) : ℝ) :
          ℂ) * Complex.exp ((((m : ℝ) * z.1 : ℝ) : ℂ) * Complex.I) by
          simp only [c, Complex.ofReal_mul]; ring,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]; ring
    dsimp [u₀]; rw [hfs, Complex.add_re, hre 1, hre (-1)]; simp [Real.cos_neg]; ring
  have hmem_s : ∀ s : ℕ, MemWienerSpace s uhat₀ := fun s ↦ (memWienerSpace_iff).mpr <|
    summable_of_ne_finset_zero (s := ({k₁, k₂} : Finset _)) fun k hk ↦ by simp [hsupp k hk]
  have hw0 : wienerNorm 0 uhat₀ = 2 * ε := by
    rw [wienerNorm_zero_eq_two_mul_tsum, tsum_eq_sum (s := ({k₁, k₂} : Finset _))
        (fun k hk ↦ by simp [hsupp k hk]), Finset.sum_pair hk₁₂,
      show uhat₀ k₁ = c by simp [uhat₀, singleMode_apply, hk₁₂],
      show uhat₀ k₂ = c by simp [uhat₀, singleMode_apply, hk₁₂.symm],
      show ‖c‖ = ε / 2 by simp [c, abs_of_pos hε_pos]]; ring
  have hpartX_u0 : ∀ z : ℝ × ℝ, partX u₀ z = -ε * Real.sin z.1 * Real.sin (π * z.2) := fun z ↦ by
    rw [partX_def, show (fun x : ℝ ↦ u₀ (x, z.2)) = fun x ↦ ε * Real.cos x * Real.sin (π * z.2) from
      funext fun x ↦ hu₀_eq (x, z.2),
      (((Real.hasDerivAt_cos z.1).const_mul ε).mul_const (Real.sin (π * z.2))).deriv]; ring
  have hpartY_u0 : ∀ z : ℝ × ℝ, partY u₀ z = ε * π * Real.cos z.1 * Real.cos (π * z.2) :=
    fun z ↦ by
      rw [partY_def, show (fun y : ℝ ↦ u₀ (z.1, y)) = fun y ↦ (ε * Real.cos z.1) * Real.sin (π * y)
        from funext fun y ↦ hu₀_eq (z.1, y),
        ((hasDerivAt_sin_mul π z.2).const_mul (ε * Real.cos z.1)).deriv]; ring
  refine ⟨uhat₀, hmem_s, hw0 ▸ scaled_lt_delta 2 C₁ ε δ
      (by dsimp [C₁]; linarith [show 0 ≤ A₁ by positivity]) hC₁ hε_pos hε_δ,
    h1NormSq_lt_of_bounds
      ((contDiff_re_fourierSineSeries_of_memWienerSpace (hmem_s 2)).of_le (by norm_num)) 1 1 π
      C₁ ε δ (by dsimp [C₁, A₁]; linarith) hC₁ hε_pos
      ((min_le_left _ _).trans (min_le_right _ _)) hε_δ
      (fun z _ ↦ by
        change |u₀ z| ≤ 1 * ε; rw [hu₀_eq, one_mul]
        exact (abs_mul_mul_le_of_le_one (Real.abs_cos_le_one _)
          (Real.abs_sin_le_one _)).trans_eq (abs_of_pos hε_pos))
      (fun z _ ↦ by
        change |partX u₀ z| ≤ 1 * ε; rw [hpartX_u0, one_mul]
        exact (abs_mul_mul_le_of_le_one (Real.abs_sin_le_one _)
          (Real.abs_sin_le_one _)).trans_eq (by rw [abs_neg, abs_of_pos hε_pos]))
      (fun z _ ↦ by
        change |partY u₀ z| ≤ π * ε; rw [hpartY_u0]
        exact (abs_mul_mul_le_of_le_one (Real.abs_cos_le_one _)
          (Real.abs_cos_le_one _)).trans_eq (by rw [abs_of_pos (mul_pos hε_pos pi_pos), mul_comm])),
    isXPeriodic_re_fourierSineSeries uhat₀,
    hasChannelDirichletBC_re_fourierSineSeries uhat₀, ?_, ?_⟩
  · rw [hasZeroMean_iff, channelIntegral_eq_swap
        (contDiff_re_fourierSineSeries_of_memWienerSpace (hmem_s 0)).continuous]
    have hinner : ∀ y : ℝ, (∫ x in (0 : ℝ)..(2 * π), u₀ (x, y)) = 0 := fun y ↦ by
      rw [show (fun x : ℝ ↦ u₀ (x, y)) = fun x ↦ (ε * Real.sin (π * y)) * Real.cos x from
        funext fun x ↦ by rw [hu₀_eq]; ring, intervalIntegral.integral_const_mul, integral_cos]
      simp
    change (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(2 * π), u₀ (x, y)) = 0
    simp_rw [hinner]; exact intervalIntegral.integral_zero
  · rintro ⟨uhat, t_k, _, _, hmem2, hpde, ht_partT, ht_T, ht_Y⟩
    have hrel_k : ∀ k : ℕ,
        nonlocalT (fun z ↦ (fourierSineSeries (uhat (t_k k)) z).re) (π / 4, 1) *
          (β - partY (fun z ↦ (fourierSineSeries (uhat (t_k k)) z).re) (π / 4, 1)) = 0 :=
      fun k ↦ boundary_pde_limit_eq_zero (hmem2 k) rfl (hpde k) (ht_partT k)
    have hzero : nonlocalT u₀ (π / 4, 1) * (β - partY u₀ (π / 4, 1)) = 0 :=
      tendsto_nhds_unique (ht_T.mul (tendsto_const_nhds.sub ht_Y)) (by simp [hrel_k])
    have hTu0_ne : nonlocalT u₀ (π / 4, 1) ≠ 0 := by
      rw [nonlocalT_def, show (fun ξ : ℝ ↦ partX u₀ (π / 4, ξ)) = fun ξ ↦
          (-ε * (Real.sqrt 2 / 2)) * Real.sin (π * ξ) from funext fun ξ ↦ by
          rw [hpartX_u0]; dsimp only; rw [Real.sin_pi_div_four],
        intervalIntegral.integral_const_mul, integral_sin_pi_one]
      exact ne_of_lt (by
        linarith [mul_pos (mul_pos hε_pos (half_pos (Real.sqrt_pos.mpr two_pos)))
          (div_pos two_pos pi_pos)])
    have hYu0_val : partY u₀ (π / 4, 1) = -ε * π * (Real.sqrt 2 / 2) := by
      rw [hpartY_u0]; dsimp only; rw [Real.cos_pi_div_four, mul_one, Real.cos_pi]; ring
    have hY_ne : β - partY u₀ (π / 4, 1) ≠ 0 := by
      rw [hYu0_val]; by_cases hβ0 : β = 0
      · subst hβ0; rw [zero_sub, show -(-ε * π * (Real.sqrt 2 / 2)) =
          ε * π * (Real.sqrt 2 / 2) by ring]
        exact ne_of_gt (mul_pos (mul_pos hε_pos pi_pos) (half_pos (Real.sqrt_pos.mpr two_pos)))
      · have hε_pi : ε * π ≤ |β| / 2 := by
          have h1 : ε ≤ |β| / (2 * π) := (min_le_right _ _).trans_eq (by dsimp [B₁]; simp [hβ0])
          exact (mul_le_mul_of_nonneg_right h1 pi_pos.le).trans_eq (by field_simp [pi_ne_zero])
        have hsq : Real.sqrt 2 / 2 < 1 := by
          linarith [show Real.sqrt 2 < 2 by rw [Real.sqrt_lt' two_pos]; norm_num]
        have hlt : |-ε * π * (Real.sqrt 2 / 2)| < |β| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos hε_pos, abs_of_pos pi_pos,
            abs_of_pos (half_pos (Real.sqrt_pos.mpr two_pos))]
          nlinarith [abs_pos.mpr hβ0, mul_pos hε_pos pi_pos]
        intro heq; have heq' : β = -ε * π * (Real.sqrt 2 / 2) := by linarith
        rw [heq'] at hlt; exact lt_irrefl _ hlt
    exact (mul_eq_zero.mp hzero).elim hTu0_ne hY_ne

/-- **Literal refutation of Theorem 2 (`\label{thm2}`, `main.tex`:208–210)**: for every $\mu > 0$,
$\alpha \le 0$, $\beta \in \mathbb{R}$, and $\delta > 0$, there exists an arbitrarily small initial
datum $\hat{u}_0 \in \bigcap_s \tilde{\mathcal{A}}^s(\Omega)$ with $2\pi$-periodicity, Dirichlet
boundary conditions, and zero spatial mean, such that no positive-time interior classical solution
`IsPositiveTimeClassicalSol μ α β u₀ u` with Fourier–sine expansion `uhat` can satisfy
`MemWienerSpace 2 (uhat t)` for Lebesgue-a.e. $t > 0$. -/
theorem thm2_classical_wiener_a2_refuted (μ α β δ : ℝ) (hμ : 0 < μ) (hα : α ≤ 0)
    (hδ : 0 < δ) :
    ∃ uhat₀ : ℤ × ℕ+ → ℂ,
      let u₀ : ℝ × ℝ → ℝ := fun z ↦ (fourierSineSeries uhat₀ z).re
      (∀ s : ℕ, MemWienerSpace s uhat₀) ∧ wienerNorm 0 uhat₀ < δ ∧ h1NormSq u₀ < δ ∧
      IsXPeriodic u₀ ∧ HasChannelDirichletBC u₀ ∧ HasZeroMean u₀ ∧
      ¬ ∃ (u : ℝ → ℝ × ℝ → ℝ) (uhat : ℝ → ℤ × ℕ+ → ℂ),
        IsPositiveTimeClassicalSol μ α β u₀ u ∧
        (∀ t : ℝ, 0 < t → ∀ z : ℝ × ℝ, u t z = (fourierSineSeries (uhat t) z).re) ∧
        (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), MemWienerSpace 2 (uhat t)) := by
  obtain ⟨uhat₀, hmem_s, hw0, hh1, hper, hbc, hzm, hno⟩ :=
    thm2_wiener_a2_refuted μ α β δ hμ hα hδ
  refine ⟨uhat₀, hmem_s, hw0, hh1, hper, hbc, hzm, ?_⟩
  rintro ⟨u, uhat, hsol, hrep, hae⟩
  have hex : ∀ k : ℕ, ∃ t ∈ Ioo (0 : ℝ) (1 / ((k : ℝ) + 1)), MemWienerSpace 2 (uhat t) := by
    intro k; let r : ℝ := 1 / ((k : ℝ) + 1); have hr : 0 < r := by positivity
    by_contra hnone; push Not at hnone
    have hae' : ∀ᵐ t ∂volume, t ∈ Ioi (0 : ℝ) → MemWienerSpace 2 (uhat t) :=
      (ae_restrict_iff' measurableSet_Ioi).mp hae
    have hsub : Ioo (0 : ℝ) r ⊆ {t : ℝ | ¬ (t ∈ Ioi (0 : ℝ) → MemWienerSpace 2 (uhat t))} :=
      fun t ht hmem ↦ hnone t ht (hmem ht.1)
    have hvol0 : volume (Ioo (0 : ℝ) r) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq (ae_iff.mp hae'))
    rw [Real.volume_Ioo, sub_zero] at hvol0; exact (ENNReal.ofReal_pos.mpr hr).ne' hvol0
  choose t_k ht_Ioo hmem2 using hex
  have ht_pos : ∀ k : ℕ, 0 < t_k k := fun k ↦ (ht_Ioo k).1
  have ht_tend : Filter.Tendsto t_k Filter.atTop (𝓝 0) := squeeze_zero
    (fun k ↦ (ht_pos k).le) (fun k ↦ (ht_Ioo k).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
  have huf : ∀ t : ℝ, 0 < t → u t = fun z ↦ (fourierSineSeries (uhat t) z).re :=
    fun t ht ↦ funext fun z ↦ hrep t ht z
  have hu0_eq : u 0 = fun z ↦ (fourierSineSeries uhat₀ z).re := funext hsol.init
  have hpi4_mem : ∀ ξ ∈ Icc (0 : ℝ) 1, (π / 4, ξ) ∈ closedChannelDomain := fun ξ hξ ↦
    mem_closedChannelDomain_iff.mpr ⟨⟨by positivity, by linarith [pi_pos]⟩, hξ⟩
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_closedChannelDomain).image_of_continuousOn
    (hsol.continuousOn_partX_Ici.mono (prod_mono Icc_subset_Ici_self Subset.rfl)).abs).bddAbove
  have hT_tend : Filter.Tendsto (fun t : ℝ ↦ nonlocalT (u t) (π / 4, 1))
      (𝓝[≥] (0 : ℝ)) (𝓝 (nonlocalT (u 0) (π / 4, 1))) := by
    simp_rw [nonlocalT_def]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := 0) (b := 1) (bound := fun _ ↦ B) ?_ ?_
      (intervalIntegrable_const (μ := volume) (a := 0) (b := 1) (c := B)) ?_
    · refine Filter.eventually_iff_exists_mem.mpr
        ⟨Icc 0 1, Icc_mem_nhdsGE zero_lt_one, fun t ht ↦ ?_⟩
      have hsub : (fun ξ ↦ (t, (π / 4, ξ))) '' uIcc 0 1 ⊆ Ici 0 ×ˢ closedChannelDomain := by
        rintro _ ⟨ξ, hξ, rfl⟩; rw [uIcc_of_le zero_le_one] at hξ; exact ⟨ht.1, hpi4_mem ξ hξ⟩
      exact ((hsol.continuousOn_partX_Ici.comp (Continuous.continuousOn (by fun_prop))
        fun ξ hξ ↦ hsub ⟨ξ, hξ, rfl⟩).aestronglyMeasurable measurableSet_uIcc).mono_set
        uIoc_subset_uIcc
    · refine Filter.eventually_iff_exists_mem.mpr ⟨Icc 0 1, Icc_mem_nhdsGE zero_lt_one,
        fun t ht ↦ ae_of_all _ fun ξ hξ ↦ ?_⟩
      rw [uIoc_of_le zero_le_one] at hξ
      simpa only [Real.norm_eq_abs, abs_abs] using
        hB ⟨(t, (π / 4, ξ)), ⟨ht, hpi4_mem ξ ⟨hξ.1.le, hξ.2⟩⟩, rfl⟩
    · refine ae_of_all _ fun ξ hξ ↦ ?_; rw [uIoc_of_le zero_le_one] at hξ
      exact (hsol.continuousOn_partX_Ici.continuousWithinAt
        ⟨le_rfl, hpi4_mem ξ ⟨hξ.1.le, hξ.2⟩⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_id.prodMk continuous_const).continuousWithinAt,
          eventually_nhdsWithin_of_forall fun t ht ↦ ⟨ht, hpi4_mem ξ ⟨hξ.1.le, hξ.2⟩⟩⟩)
  have hY_tend : Filter.Tendsto (fun t : ℝ ↦ partY (u t) (π / 4, 1))
      (𝓝[≥] (0 : ℝ)) (𝓝 (partY (u 0) (π / 4, 1))) :=
    (hsol.continuousOn_partY_Ici.continuousWithinAt
      ⟨le_rfl, hpi4_mem 1 ⟨zero_le_one, le_rfl⟩⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_id.prodMk continuous_const).continuousWithinAt,
        eventually_nhdsWithin_of_forall fun t ht ↦ ⟨ht, hpi4_mem 1 ⟨zero_le_one, le_rfl⟩⟩⟩)
  have ht_nhdsGE : Filter.Tendsto t_k Filter.atTop (𝓝[≥] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht_tend, Filter.Eventually.of_forall fun k ↦ (ht_pos k).le⟩
  have hpartT_eq : ∀ k : ℕ, ∀ z : ℝ × ℝ,
      partT u (t_k k) z = partT (fun t w ↦ (fourierSineSeries (uhat t) w).re) (t_k k) z := by
    intro k z; rw [partT_def, partT_def]
    exact Filter.EventuallyEq.deriv_eq (by
      filter_upwards [Ioi_mem_nhds (ht_pos k)] with s hs; exact hrep s hs z)
  refine hno ⟨uhat, t_k, ht_pos, ht_tend, hmem2, fun k y hy ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
  · have hpde := hsol.pde_pos (t_k k) (ht_pos k) (π / 4, y)
      ((mem_channelDomain_iff).mpr ⟨⟨by positivity, by linarith [pi_pos]⟩, hy⟩)
    rw [← hpartT_eq k (π / 4, y)]; simpa only [huf (t_k k) (ht_pos k)] using hpde
  · have htop0 : partT u (t_k k) (π / 4, 1) = 0 := by
      rw [partT_def]
      have hev : (fun s : ℝ ↦ u s (π / 4, 1)) =ᶠ[𝓝 (t_k k)] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds (ht_pos k)] with s hs
        rw [hrep s hs (π / 4, 1), fourierSineSeries_at_y_one, Complex.zero_re]
      rw [hev.deriv_eq, deriv_const]
    have hslice := (hsol.continuousOn_partT_pos.continuousWithinAt
      ⟨mem_Ioi.mpr (ht_pos k), hpi4_mem 1 ⟨zero_le_one, le_rfl⟩⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousWithinAt, by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
          exact ⟨mem_Ioi.mpr (ht_pos k), hpi4_mem y ⟨hy.1.le, hy.2.le⟩⟩⟩)
    change Filter.Tendsto (fun y ↦ partT u (t_k k) (π / 4, y)) (𝓝[<] 1)
      (𝓝 (partT u (t_k k) (π / 4, 1))) at hslice
    rw [htop0] at hslice; exact hslice.congr fun y ↦ hpartT_eq k (π / 4, y)
  · have hcomp : Filter.Tendsto (fun k ↦ nonlocalT (u (t_k k)) (π / 4, 1)) Filter.atTop
        (𝓝 (nonlocalT (u 0) (π / 4, 1))) := hT_tend.comp ht_nhdsGE
    simpa only [← huf (t_k _) (ht_pos _), hu0_eq] using hcomp
  · have hcomp : Filter.Tendsto (fun k ↦ partY (u (t_k k)) (π / 4, 1)) Filter.atTop
        (𝓝 (partY (u 0) (π / 4, 1))) := hY_tend.comp ht_nhdsGE
    simpa only [← huf (t_k _) (ht_pos _), hu0_eq] using hcomp

/-! ### Non-Vacuity Witnesses: Joint Satisfaction of All Standing Hypotheses -/

/-- Any classical solution `IsAtmosphericWaveSolution μ α β u₀ u` with continuous spatial gradients
on $[0, \infty) \times \overline{\Omega}$ satisfies `IsPositiveTimeClassicalSol μ α β u₀ u`;
in particular, `verticalShearSolution` inhabits `IsPositiveTimeClassicalSol`. -/
theorem isPositiveTimeClassicalSol_of_isAtmosphericWaveSolution {μ α β : ℝ} {u₀ : ℝ × ℝ → ℝ}
    {u : ℝ → ℝ × ℝ → ℝ} (hsol : IsAtmosphericWaveSolution μ α β u₀ u)
    (hx : Continuous fun p : ℝ × (ℝ × ℝ) ↦ partX (u p.1) p.2)
    (hy : Continuous fun p : ℝ × (ℝ × ℝ) ↦ partY (u p.1) p.2) :
    IsPositiveTimeClassicalSol μ α β u₀ u :=
  { init := hsol.init, xPeriodic_pos := fun t ht ↦ hsol.xPeriodic t ht.le,
    dirichletBC_pos := fun t ht ↦ hsol.dirichletBC t ht.le,
    spatialSmooth_pos := fun t ht ↦ (hsol.spatialSmooth t ht.le).of_le (by norm_num),
    timeDifferentiable_pos := fun z t ht ↦ hsol.timeDifferentiable z t ht.le,
    continuousOn_partT_pos := hsol.continuous_partT.continuousOn,
    continuousOn_partX_Ici := hx.continuousOn, continuousOn_partY_Ici := hy.continuousOn,
    pde_pos := fun t ht z hz ↦ hsol.pde t ht.le z (channelDomain_subset_closedChannelDomain hz) }

private theorem partXY_verticalShearSolution (μ α A t : ℝ) (z : ℝ × ℝ) :
    partXY (verticalShearSolution μ α A t) z = 0 := by
  rw [partXY_def, partX_def, show (fun x : ℝ ↦ partY (verticalShearSolution μ α A t) (x, z.2)) =
    fun _ ↦ partY (verticalShearSolution μ α A t) (0, z.2) from
    funext fun _ ↦ by simp [partY_verticalShearSolution], deriv_const]

/-- For every $\mu > 0$, $\alpha \le 0$, and $A \in \mathbb{R}$, the explicit global classical
solution `verticalShearSolution μ α A` satisfies `HasGlobalH1L2H2Regularity`. -/
theorem verticalShearSolution_hasGlobalH1L2H2Regularity (μ α A : ℝ) (hμ : 0 < μ) (hα : α ≤ 0) :
    HasGlobalH1L2H2Regularity (verticalShearSolution μ α A) := by
  let r : ℝ := 4 * π ^ 2 * μ - α
  have hr : 0 < r := by dsimp [r]; linarith [show 0 < 4 * π ^ 2 * μ by positivity]
  have hcont_u : Continuous fun p : ℝ × (ℝ × ℝ) ↦ verticalShearSolution μ α A p.1 p.2 := by
    simp_rw [verticalShearSolution_def]; fun_prop
  refine hasGlobalH1L2H2Regularity_of_exp_decay |A| (2 * π * |A|) (4 * π ^ 2 * |A|) r hr
    (fun t ↦ by simp_rw [show verticalShearSolution μ α A t = fun z ↦ A * Real.exp (-r * t) *
      Real.sin (2 * π * z.2) from funext (verticalShearSolution_def μ α A t)]; fun_prop)
    hcont_u (by simp_rw [partY_verticalShearSolution]; fun_prop)
    (by simp_rw [partYY_verticalShearSolution]; exact continuous_const.mul hcont_u)
    (partX_verticalShearSolution μ α A) (partXX_verticalShearSolution μ α A)
    (partXY_verticalShearSolution μ α A)
    (fun _ z ↦ by
      rw [verticalShearSolution_def, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _))
    (fun _ z ↦ by
      rw [partY_verticalShearSolution, abs_mul, abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * π), abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans_eq (by ring))
    fun _ z ↦ by
      rw [partYY_verticalShearSolution, verticalShearSolution_def, abs_mul, abs_neg,
        abs_of_pos (by positivity : 0 < 4 * π ^ 2), abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
        (Real.abs_sin_le_one _)) (by positivity)).trans_eq (by dsimp [r]; ring)

/-- `verticalShearSolution μ α A t z` coincides everywhere with the real Fourier–sine series of a
single vertical mode at $(0, 2)$. -/
theorem verticalShearSolution_eq_re_fourierSineSeries (μ α A t : ℝ) (z : ℝ × ℝ) :
    verticalShearSolution μ α A t z =
      (fourierSineSeries (fun k ↦ if k = (0, ⟨2, by decide⟩) then
        (A * Real.exp (-(4 * π ^ 2 * μ - α) * t) : ℂ) else 0) z).re := by
  change _ = (fourierSineSeries (singleMode (0, ⟨2, by decide⟩)
    (A * Real.exp (-(4 * π ^ 2 * μ - α) * t) : ℂ)) z).re
  rw [fourierSineSeries_singleMode, sineFourierBasis_def, verticalShearSolution_def]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, PNat.mk_coe,
    Nat.cast_ofNat, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- For every $\mu > 0$, $\alpha \le 0$, and $A \in \mathbb{R}$, the single-mode Fourier–sine
representation of `verticalShearSolution μ α A` satisfies `HasGlobalWienerA0L1A2Regularity`. -/
theorem verticalShearSolution_hasGlobalWienerA0L1A2Regularity (μ α A : ℝ) (hμ : 0 < μ)
    (hα : α ≤ 0) :
    HasGlobalWienerA0L1A2Regularity (fun t k ↦
      if k = (0, ⟨2, by decide⟩) then (A * Real.exp (-(4 * π ^ 2 * μ - α) * t) : ℂ) else 0) := by
  let k₀ : ℤ × ℕ+ := (0, ⟨2, by decide⟩); let r : ℝ := 4 * π ^ 2 * μ - α
  have hr : 0 < r := by dsimp [r]; linarith [show 0 < 4 * π ^ 2 * μ by positivity]
  let uhat : ℝ → ℤ × ℕ+ → ℂ := fun t ↦ singleMode k₀ (A * Real.exp (-r * t) : ℂ)
  change HasGlobalWienerA0L1A2Regularity uhat
  have hnorm_c : ∀ t : ℝ, ‖((A * Real.exp (-r * t) : ℝ) : ℂ)‖ = |A| * Real.exp (-r * t) :=
    fun t ↦ by rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hw0 : (fun t ↦ wienerNorm 0 (uhat t)) = fun t ↦ 2 * |A| * Real.exp (-r * t) := funext fun t ↦
    by rw [wienerNorm_singleMode, wienerWeight_zero, ← Complex.ofReal_mul, hnorm_c]; ring
  have hw2 : (fun t ↦ wienerNorm 2 (uhat t)) = fun t ↦ 4 * |A| * Real.exp (-r * t) := funext fun t ↦
    by rw [wienerNorm_singleMode, wienerWeight_two,
      show ((k₀.1 : ℝ) ^ 2 + ((k₀.2 : ℕ) : ℝ) ^ 2) = 4 by norm_num [k₀],
      ← Complex.ofReal_mul, hnorm_c]; ring
  refine ⟨fun t _ ↦ memWienerSpace_singleMode 0 k₀ _,
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ memWienerSpace_singleMode 2 k₀ _,
    hw0 ▸ (by fun_prop : Continuous fun t ↦ _).continuousOn, fun t₀ _ ↦ by
      rw [show (fun t ↦ wienerNorm 0 (fun k ↦ uhat t k - uhat t₀ k)) =
          fun t ↦ 2 * |A * Real.exp (-r * t) - A * Real.exp (-r * t₀)| from funext fun t ↦ by
        rw [show (fun k ↦ uhat t k - uhat t₀ k) = singleMode k₀ ((A * Real.exp (-r * t) -
            A * Real.exp (-r * t₀) : ℝ) : ℂ) from funext fun k ↦ by
              by_cases hk : k = k₀ <;> simp [uhat, singleMode_apply, hk],
          wienerNorm_singleMode, wienerWeight_zero, Complex.norm_real, Real.norm_eq_abs]]
      have hc : Continuous fun t : ℝ ↦ 2 * |A * Real.exp (-r * t) - A * Real.exp (-r * t₀)| := by
        fun_prop
      simpa only [sub_self, abs_zero, mul_zero] using
        (hc.continuousAt (x := t₀)).continuousWithinAt (s := Ici (0 : ℝ)) |>.tendsto,
    ⟨2 * |A|, by positivity, fun t ht ↦ by
      rw [congr_fun hw0 t]
      exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith))
        (by positivity)).trans_eq (mul_one _)⟩,
    ⟨4 * |A| / r, by positivity,
      fun T _ ↦ hw2 ▸ (by fun_prop : Continuous fun t ↦ _).intervalIntegrable 0 T, fun T _ ↦ by
        rw [hw2, intervalIntegral.integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (integral_exp_neg_const_le hr (T := T))
          (by positivity)).trans_eq (by ring)⟩⟩

/-- **Intended-domain non-vacuity**: for all $\mu > 0$, $\alpha \le 0$, $\beta \in \mathbb{R}$,
and $\delta > 0$, all standing solution, positive-time interior PDE, smoothness, zero-mean, Sobolev
energy, Wiener regularity, and smallness hypotheses are jointly inhabited by a non-trivial
classical solution. -/
theorem standingHypotheses_nonvacuous (μ α β δ : ℝ) (hμ : 0 < μ) (hα : α ≤ 0) (hδ : 0 < δ) :
    ∃ (u₀ : ℝ × ℝ → ℝ) (u : ℝ → ℝ × ℝ → ℝ) (uhat : ℝ → ℤ × ℕ+ → ℂ),
      IsAtmosphericWaveSolution μ α β u₀ u ∧ IsPositiveTimeClassicalSol μ α β u₀ u ∧
      ContDiff ℝ 3 (Function.uncurry u) ∧ HasZeroMean u₀ ∧ HasGlobalH1L2H2Regularity u ∧
      HasGlobalWienerA0L1A2Regularity uhat ∧ (∀ t z, u t z = (fourierSineSeries (uhat t) z).re) ∧
      0 < linfNorm u₀ ∧ linfNorm u₀ < δ ∧ h1NormSq u₀ < δ ∧ wienerNorm 0 (uhat 0) < δ := by
  let A₀ : ℝ := 2 * π * (1 ^ 2 + 0 ^ 2 + (2 * π) ^ 2); let C : ℝ := A₀ + 4
  have hC : 0 < C := by positivity
  let A : ℝ := min (δ / (2 * C)) (1 / 2)
  have hA_pos : 0 < A := lt_min (by positivity) (by norm_num)
  let u := verticalShearSolution μ α A; let u₀ := u 0
  let uhat : ℝ → ℤ × ℕ+ → ℂ := fun t k ↦
    if k = (0, ⟨2, by decide⟩) then (A * Real.exp (-(4 * π ^ 2 * μ - α) * t) : ℂ) else 0
  obtain ⟨hsol, hzm, hval, _⟩ := verticalShearSolution_isAtmosphericWaveSolution μ α β A hA_pos.ne'
  have hjoint : ContDiff ℝ 3 (Function.uncurry u) := by
    rw [show Function.uncurry u = fun p : ℝ × (ℝ × ℝ) ↦ verticalShearSolution μ α A p.1 p.2 from
      rfl]; simp_rw [verticalShearSolution_def]; fun_prop
  have hu0_bd : ∀ z ∈ closedChannelDomain, |u₀ z| ≤ 1 * A := fun z _ ↦ by
    dsimp [u₀, u]; rw [verticalShearSolution_def, mul_zero, Real.exp_zero, mul_one, abs_mul,
      abs_of_pos hA_pos, one_mul]; exact mul_le_of_le_one_right hA_pos.le (Real.abs_sin_le_one _)
  have hlinf_eq : linfNorm u₀ = A := linfNorm_eq_of_at_quarterPoint
    (hsol.spatialSmooth 0 le_rfl).continuous hA_pos.le hval
    fun z hz ↦ (hu0_bd z hz).trans_eq (one_mul A)
  have hpos_sol : IsPositiveTimeClassicalSol μ α β u₀ u :=
    isPositiveTimeClassicalSol_of_isAtmosphericWaveSolution hsol
      (by simp_rw [show ∀ p : ℝ × (ℝ × ℝ), partX (u p.1) p.2 = 0 from fun p ↦
        partX_verticalShearSolution μ α A p.1 p.2]; exact continuous_const)
      (by simp_rw [show ∀ p : ℝ × (ℝ × ℝ), partY (u p.1) p.2 =
        partY (verticalShearSolution μ α A p.1) p.2 from fun _ ↦ rfl,
        partY_verticalShearSolution]; fun_prop)
  have hC1 : 1 ≤ C := by dsimp [C]; linarith [show 0 ≤ A₀ by positivity]
  have hC2 : 2 ≤ C := by dsimp [C]; linarith [show 0 ≤ A₀ by positivity]
  refine ⟨u₀, u, uhat, hsol, hpos_sol, hjoint, hzm,
    verticalShearSolution_hasGlobalH1L2H2Regularity μ α A hμ hα,
    verticalShearSolution_hasGlobalWienerA0L1A2Regularity μ α A hμ hα,
    fun t z ↦ verticalShearSolution_eq_re_fourierSineSeries μ α A t z, hlinf_eq ▸ hA_pos,
    hlinf_eq ▸ (one_mul A ▸ scaled_lt_delta 1 C A δ hC1 hC hA_pos (min_le_left _ _)),
    h1NormSq_lt_of_bounds ((hsol.spatialSmooth 0 le_rfl).of_le (by norm_num))
      1 0 (2 * π) C A δ (by dsimp [C, A₀]; linarith) hC hA_pos (min_le_right _ _)
      (min_le_left _ _) hu0_bd (fun z _ ↦ by rw [partX_verticalShearSolution, abs_zero, zero_mul])
      (fun z _ ↦ by
        rw [partY_verticalShearSolution, mul_zero, Real.exp_zero, mul_one, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * π * A)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)), ?_⟩
  have hmode : uhat 0 = singleMode (0, ⟨2, by decide⟩) (A : ℂ) := by
    ext k; simp [uhat, singleMode_apply]
  rw [hmode, wienerNorm_singleMode, wienerWeight_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hA_pos]
  exact scaled_lt_delta 2 C A δ hC2 hC hA_pos (min_le_left _ _)

end Papers.arxiv_2401_09564
