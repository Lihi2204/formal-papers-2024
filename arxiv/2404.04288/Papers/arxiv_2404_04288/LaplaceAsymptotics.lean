module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "On the convergence of Newton
   series and the asymptotics of finite differences", arXiv:2404.04288,
   https://arxiv.org/abs/2404.04288. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04288.FiniteDifferenceDefs
public import Papers.arxiv_2404_04288.LaplaceDefs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymptotics of Finite Differences for Laplace Transforms

Formalizes Proposition 1, Theorem 1, its conditional-convergence extension on $\mathcal{C}_L(T)$,
Corollary 1, non-vacuity and sharpness witnesses, and a refutation of the general Section 2
conditional-convergence divergence remark (`manuscript.tex:265-269`), proving that Theorem 1
extends throughout the entire conditional convergence region $\mathcal{C}_L(T)$.

## Main declarations

- `Papers.arxiv_2404_04288.tendsto_forwardDiff_laplaceCondIntegral_zero`: convergence to zero of
  forward differences of the conditional Laplace integral `laplaceCondIntegral m` on
  $\mathcal{C}_L(m)$.
- `Papers.arxiv_2404_04288.theorem1_forwardDiff_tendsto_zero`,
  `Papers.arxiv_2404_04288.theorem1_forwardDiff_tendsto_zero_of_cond`,
  `Papers.arxiv_2404_04288.prop1_forwardDiff_tendsto_zero`: convergence to zero of forward
  differences on $\mathcal{A}_L(T)$ and on all of $\mathcal{C}_L(T)$.
- `Papers.arxiv_2404_04288.corollary1_backwardDiff_tendsto_zero`: backward difference
  convergence to zero via reflection.
- `Papers.arxiv_2404_04288.nonvacuity_theorem1`,
  `Papers.arxiv_2404_04288.sharpness_neg_dirac_diverges`,
  `Papers.arxiv_2404_04288.alternatingHarmonicStep`,
  `Papers.arxiv_2404_04288.sharpness_cond_not_abs_conv`: non-vacuity and sharpness witnesses.
- `Papers.arxiv_2404_04288.not_remark_condConvSet_diverges`: refutation of the general Section 2
  remark claiming divergence on $\mathcal{C}_L(T)$.

## Source correspondence

In `manuscript.tex`:
- Proposition 1 (`manuscript.tex:127-132`): `prop1_forwardDiff_tendsto_zero`.
- Theorem 1 (`manuscript.tex:203-261`): `theorem1_forwardDiff_tendsto_zero`.
- Remark (`manuscript.tex:265-269`): `not_remark_condConvSet_diverges` (see errata; Theorem 1
  extends to $\mathcal{C}_L(T)$ via `theorem1_forwardDiff_tendsto_zero_of_cond`).
- Corollary 1 (`manuscript.tex:271-283`): `corollary1_backwardDiff_tendsto_zero`.

## Formalization Notes

The remark at `manuscript.tex:265-269` is refuted in its general claim: Theorem 1 extends
unconditionally to all $z \in \mathcal{C}_L(T)$ (`theorem1_forwardDiff_tendsto_zero_of_cond`,
refuting `not_remark_condConvSet_diverges`).
-/

public section

namespace Papers.arxiv_2404_04288

open Complex Filter Finset MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

/-! ### Helper bounds for Theorem 1 (absolute and conditional convergence) -/

private lemma norm_cexp_neg_mul_sub_one_lt_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    ‖Complex.exp (-(a : ℂ) * (b : ℂ)) - 1‖ = 1 - Real.exp (-a * b) ∧
      ‖Complex.exp (-(a : ℂ) * (b : ℂ)) - 1‖ < 1 := by
  have hcast :
      Complex.exp (-(a : ℂ) * (b : ℂ)) - 1 = ((Real.exp (-a * b) - 1 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hle : Real.exp (-a * b) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpos : 0 < Real.exp (-a * b) := Real.exp_pos _
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle)]
  exact ⟨by ring, by linarith⟩

private lemma tendsto_forwardDiff_singular_sum_zero {s : Finset (ℝ × ℕ)} {b : ℝ × ℕ → ℂ}
    (hs : ∀ p ∈ s, 0 ≤ p.1) (z : ℂ) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ ∑ r ∈ s,
      b r * forwardDiff h n (fun w ↦ w ^ r.2 * Complex.exp (-(r.1 : ℂ) * w)) z)
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ ∑ r ∈ s,
      b r * forwardDiff h n (fun w ↦ w ^ r.2 * Complex.exp (-(r.1 : ℂ) * w)) z)
      atTop (𝓝 (∑ _r ∈ s, (0 : ℂ))) := by
    refine tendsto_finsetSum s fun r hr ↦ ?_
    have hnorm : ‖Complex.exp (-(r.1 : ℂ) * (h : ℂ)) - 1‖ < 1 :=
      (norm_cexp_neg_mul_sub_one_lt_one (hs r hr) hh).2
    have hterm := tendsto_forwardDiff_poly_mul_cexp_zero h (Polynomial.X ^ r.2) (-(r.1 : ℂ)) z hnorm
    have hcongr : ∀ n : ℕ,
        forwardDiff h n (fun w ↦ w ^ r.2 * Complex.exp (-(r.1 : ℂ) * w)) z =
          forwardDiff h n (fun w ↦ (Polynomial.X ^ r.2).eval w *
            Complex.exp (-(r.1 : ℂ) * w)) z := fun n ↦
      forwardDiff_congr fun k _ ↦ by simp [Polynomial.eval_pow, Polynomial.eval_X]
    simp_rw [hcongr]
    simpa only [mul_zero] using tendsto_const_nhds.mul hterm
  simpa only [Finset.sum_const_zero] using h0

private lemma tendsto_forwardDiff_laplaceFunc_zero {m : ℝ → ℂ} {z : ℂ}
    (hz : z ∈ laplaceAbsConvSet m) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ forwardDiff h n (laplaceFunc m) z) atTop (𝓝 0) := by
  have hrewrite : (fun n : ℕ ↦ forwardDiff h n (laplaceFunc m) z) =
      fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ),
        (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n * (Complex.exp (-z * (t : ℂ)) * m t) := by
    ext n
    rw [(lemma1_forwardDiff_laplace_abs (fun _ _ ↦ rfl) n hh.le hz).2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    ring
  rw [hrewrite]
  have hF_int : Integrable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * m t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := (mem_laplaceAbsConvSet_iff m z).mp hz
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun t : ℝ ↦ (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n *
        (Complex.exp (-z * (t : ℂ)) * m t)) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n ↦
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hF_int.aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      ‖(Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n * (Complex.exp (-z * (t : ℂ)) * m t)‖ ≤
        ‖Complex.exp (-z * (t : ℂ)) * m t‖ := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hlt : ‖Complex.exp (-(h : ℂ) * (t : ℂ)) - 1‖ < 1 :=
      (norm_cexp_neg_mul_sub_one_lt_one hh.le (Set.mem_Ioi.mp ht)).2
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hlt.le)
  have hlim : ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun n : ℕ ↦ (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n *
        (Complex.exp (-z * (t : ℂ)) * m t)) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hlt : ‖Complex.exp (-(h : ℂ) * (t : ℂ)) - 1‖ < 1 :=
      (norm_cexp_neg_mul_sub_one_lt_one hh.le (Set.mem_Ioi.mp ht)).2
    have hp : Tendsto (fun n : ℕ ↦ (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt
    simpa only [zero_mul] using hp.mul tendsto_const_nhds
  simpa using tendsto_integral_of_dominated_convergence
    (fun t : ℝ ↦ ‖Complex.exp (-z * (t : ℂ)) * m t‖) hmeas hF_int.norm hbound hlim

private lemma hasDerivAt_one_sub_exp_pow {h : ℝ} {n : ℕ} (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (1 - Real.exp (-h * x)) ^ n)
      ((n : ℝ) * h * Real.exp (-h * t) * (1 - Real.exp (-h * t)) ^ (n - 1)) t := by
  have hlin : HasDerivAt (fun x : ℝ ↦ -h * x) (-h) t := by
    simpa using (hasDerivAt_id t).const_mul (-h)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-h * x)) (Real.exp (-h * t) * (-h)) t :=
    hlin.exp
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-h * x)) (-(Real.exp (-h * t) * (-h))) t :=
    hexp.const_sub 1
  convert hsub.pow n using 1
  ring

/-- Convergence to zero of forward differences of the conditional Laplace integral
`laplaceCondIntegral m` at any $z \in \mathcal{C}_L(m)$ for any step $h > 0$. -/
theorem tendsto_forwardDiff_laplaceCondIntegral_zero {m : ℝ → ℂ} {z : ℂ}
    (hz : z ∈ laplaceCondConvSet m) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ forwardDiff h n (laplaceCondIntegral m) z) atTop (𝓝 0) := by
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ)) * m t
  let L : ℂ := laplaceCondIntegral m z
  let H : ℝ → ℂ := fun R ↦ ∫ t in Set.Ioc (0 : ℝ) R, F t
  let G : ℝ → ℂ := fun R ↦ L - H R
  have hF_int : ∀ R > (0 : ℝ), IntegrableOn F (Set.Ioc (0 : ℝ) R) :=
    ((mem_laplaceCondConvSet_iff m z).mp hz).1
  have hH_tend : Tendsto H atTop (𝓝 L) := tendsto_laplaceCondIntegral_of_mem hz
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    simpa [G, sub_self] using (tendsto_const_nhds (x := L)).sub hH_tend
  have hH_cont : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, (Set.Ioi (0 : ℝ)).indicator F t) := by
    refine intervalIntegral.continuous_primitive (fun a b ↦ ?_) 0
    rw [intervalIntegrable_iff]
    let R : ℝ := max 1 (max a b)
    have hsub : Set.uIoc a b ∩ Set.Ioi (0 : ℝ) ⊆ Set.Ioc (0 : ℝ) R := fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, by
      rcases Set.mem_uIoc.mp ht1 with ⟨_, hlt⟩ | ⟨_, hlt⟩
      · exact hlt.trans ((le_max_right a b).trans (le_max_right 1 _))
      · exact hlt.trans ((le_max_left a b).trans (le_max_right 1 _))⟩
    rw [← integrable_indicator_iff measurableSet_uIoc]
    have hrew : (Set.uIoc a b).indicator ((Set.Ioi (0 : ℝ)).indicator F) =
        (Set.uIoc a b ∩ Set.Ioi (0 : ℝ)).indicator F := by
      ext t
      by_cases ht1 : t ∈ Set.uIoc a b <;> by_cases ht2 : t ∈ Set.Ioi (0 : ℝ) <;> simp [ht1, ht2]
    rw [hrew, integrable_indicator_iff (measurableSet_uIoc.inter measurableSet_Ioi)]
    exact (hF_int R (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mono_set hsub
  have hH_eq : ∀ s ≥ (0 : ℝ), H s = ∫ t in (0 : ℝ)..s, (Set.Ioi (0 : ℝ)).indicator F t := by
    intro s hs
    rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht.1)]
  have hH_aesm : AEStronglyMeasurable H (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hH_cont.continuousOn.congr fun s hs ↦ hH_eq s (Set.mem_Ioi.mp hs).le).aestronglyMeasurable
      measurableSet_Ioi
  have hG_aesm : AEStronglyMeasurable G (volume.restrict (Set.Ioi (0 : ℝ))) :=
    aestronglyMeasurable_const.sub hH_aesm
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hH_tend 1 zero_lt_one
  let R₀ : ℝ := max 1 R₁
  let B : ℝ := max (‖L‖ + 1) (∫ t in Set.Ioc (0 : ℝ) R₀, ‖F t‖) + ‖L‖
  have hH_bound :
      ∀ s ∈ Set.Ioi (0 : ℝ), ‖H s‖ ≤ max (‖L‖ + 1) (∫ t in Set.Ioc (0 : ℝ) R₀, ‖F t‖) :=
    fun s _ ↦ by
      by_cases hsR : R₀ ≤ s
      · have hdist : ‖H s - L‖ < 1 := by
          simpa [Complex.dist_eq, H, F] using hR₁ s ((le_max_right _ _).trans hsR)
        have hle : ‖H s‖ ≤ ‖L‖ + 1 := by
          calc ‖H s‖ = ‖(H s - L) + L‖ := by ring_nf
            _ ≤ ‖H s - L‖ + ‖L‖ := norm_add_le _ _
            _ ≤ 1 + ‖L‖ := by linarith
            _ = ‖L‖ + 1 := add_comm _ _
        exact hle.trans (le_max_left _ _)
      · exact ((norm_integral_le_integral_norm _).trans (setIntegral_mono_set
          (hF_int R₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall (Set.Ioc_subset_Ioc_right (le_of_not_ge hsR))))).trans
          (le_max_right _ _)
  have hG_bound : ∀ s ∈ Set.Ioi (0 : ℝ), ‖G s‖ ≤ B := fun s hs ↦ by
    calc ‖G s‖ = ‖L - H s‖ := rfl
      _ ≤ ‖L‖ + ‖H s‖ := norm_sub_le _ _
      _ ≤ ‖L‖ + max (‖L‖ + 1) (∫ t in Set.Ioc (0 : ℝ) R₀, ‖F t‖) := by
          gcongr; exact hH_bound s hs
      _ = B := by ring
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hG_bound 1 (by norm_num))
  have hformula : ∀ n : ℕ, 1 ≤ n →
      let φ : ℝ → ℝ := fun t ↦ (1 - Real.exp (-h * t)) ^ n
      let φ' : ℝ → ℝ :=
        fun t ↦ (n : ℝ) * h * Real.exp (-h * t) * (1 - Real.exp (-h * t)) ^ (n - 1)
      IntegrableOn (fun s : ℝ ↦ (φ' s : ℂ) * G s) (Set.Ioi (0 : ℝ)) ∧
        forwardDiff h n (laplaceCondIntegral m) z =
          (-1 : ℂ) ^ n * ∫ s in Set.Ioi (0 : ℝ), (φ' s : ℂ) * G s := by
    intro n hn φ φ'
    have hφ0 : φ 0 = 0 := by
      dsimp only [φ]
      simp [zero_pow (Nat.one_le_iff_ne_zero.mp hn)]
    have hφ_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ φ t ∧ φ t ≤ 1 := fun t ht ↦ by
      have h0 : 0 ≤ 1 - Real.exp (-h * t) := by
        linarith [Real.exp_le_one_iff.mpr (by nlinarith : -h * t ≤ 0)]
      have h1 : 1 - Real.exp (-h * t) ≤ 1 := by linarith [Real.exp_pos (-h * t)]
      exact ⟨pow_nonneg h0 n, pow_le_one₀ h0 h1⟩
    have hφ'_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ φ' s := fun s hs ↦ by
      have h0 : 0 ≤ 1 - Real.exp (-h * s) := by
        linarith [Real.exp_le_one_iff.mpr (by nlinarith : -h * s ≤ 0)]
      dsimp only [φ']
      positivity
    have hφ'_int_Ioc : ∀ t R : ℝ, t ≤ R →
        ∫ s in Set.Ioc t R, φ' s = φ R - φ t := fun t R htR ↦ by
      rw [← intervalIntegral.integral_of_le htR]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_one_sub_exp_pow s) (Continuous.intervalIntegrable (by fun_prop) t R)
    have hφ'_int_Ioi : IntegrableOn φ' (Set.Ioi (0 : ℝ)) := by
      have hexp_int :
          Integrable (fun s : ℝ ↦ ((n : ℝ) * h) * Real.exp (-h * s))
            (volume.restrict (Set.Ioi (0 : ℝ))) := by
        simpa [mul_assoc] using
          ((integrableOn_exp_mul_Ioi (a := -h) (by linarith) 0).const_mul ((n : ℝ) * h))
      refine hexp_int.mono (Continuous.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
      have hle1 : (1 - Real.exp (-h * s)) ^ (n - 1) ≤ 1 := by
        have h0 : 0 ≤ 1 - Real.exp (-h * s) := by
          linarith [Real.exp_le_one_iff.mpr (by nlinarith : -h * s ≤ 0)]
        have h1 : 1 - Real.exp (-h * s) ≤ 1 := by linarith [Real.exp_pos (-h * s)]
        exact pow_le_one₀ h0 h1
      rw [Real.norm_of_nonneg (hφ'_nonneg s hs0), Real.norm_of_nonneg (by positivity)]
      calc (n : ℝ) * h * Real.exp (-h * s) * (1 - Real.exp (-h * s)) ^ (n - 1)
          ≤ (n : ℝ) * h * Real.exp (-h * s) * 1 := by gcongr
        _ = (n : ℝ) * h * Real.exp (-h * s) := mul_one _
    have htail_int : IntegrableOn (fun s : ℝ ↦ (φ' s : ℂ) * G s) (Set.Ioi (0 : ℝ)) := by
      refine (hφ'_int_Ioi.const_mul B).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hG_aesm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ'_nonneg s (Set.mem_Ioi.mp hs).le)]
      calc φ' s * ‖G s‖ ≤ φ' s * B :=
            mul_le_mul_of_nonneg_left (hG_bound s hs) (hφ'_nonneg s (Set.mem_Ioi.mp hs).le)
        _ = B * φ' s := mul_comm _ _
    have hfubini : ∀ R > (0 : ℝ),
        ∫ t in Set.Ioc (0 : ℝ) R, (φ t : ℂ) * F t =
          -(φ R : ℂ) * G R + ∫ s in Set.Ioc (0 : ℝ) R, (φ' s : ℂ) * G s := by
      intro R hR
      let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) R)
      have hμ_fin : IsFiniteMeasure μ := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top
      let K : ℝ × ℝ → ℂ :=
        ({p : ℝ × ℝ | p.1 < p.2}).indicator (fun p ↦ F p.1 * (φ' p.2 : ℂ))
      have hK_int : Integrable K (μ.prod μ) :=
        ((hF_int R hR).mul_prod (Continuous.integrableOn_Ioc
          (f := fun s : ℝ ↦ (φ' s : ℂ)) (by fun_prop))).indicator
          (isOpen_lt continuous_fst continuous_snd).measurableSet
      have hswap := (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
      have hlhs : ∫ t, (∫ s, K (t, s) ∂μ) ∂μ =
          (φ R : ℂ) * H R - ∫ t in Set.Ioc (0 : ℝ) R, (φ t : ℂ) * F t := by
        have hinner : Set.EqOn (fun t : ℝ ↦ ∫ s, K (t, s) ∂μ)
            (fun t : ℝ ↦ (φ R : ℂ) * F t - (φ t : ℂ) * F t) (Set.Ioc (0 : ℝ) R) :=
          fun t ht ↦ by
            have hK_eq : (fun s : ℝ ↦ K (t, s)) =
                (Set.Ioi t).indicator (fun s ↦ F t * (φ' s : ℂ)) := by
              ext s
              by_cases hts : t < s <;> simp [K, hts]
            dsimp only
            rw [hK_eq, integral_indicator measurableSet_Ioi]
            dsimp only [μ]
            rw [Measure.restrict_restrict measurableSet_Ioi]
            have hinter : Set.Ioi t ∩ Set.Ioc (0 : ℝ) R = Set.Ioc t R := by
              ext s
              simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
              exact ⟨fun ⟨hts, _, hsR⟩ ↦ ⟨hts, hsR⟩,
                fun ⟨hts, hsR⟩ ↦ ⟨hts, ht.1.trans hts, hsR⟩⟩
            have hofReal : ∫ s in Set.Ioc t R, (φ' s : ℂ) =
                ((∫ s in Set.Ioc t R, φ' s : ℝ) : ℂ) := integral_ofReal
            rw [hinter, integral_const_mul, hofReal, hφ'_int_Ioc t R ht.2]
            push_cast
            ring
        dsimp only [μ] at hswap ⊢
        have hint1 : IntegrableOn (fun t : ℝ ↦ (φ R : ℂ) * F t) (Set.Ioc (0 : ℝ) R) :=
          (hF_int R hR).const_mul _
        have hint2 : IntegrableOn (fun t : ℝ ↦ (φ t : ℂ) * F t) (Set.Ioc (0 : ℝ) R) := by
          refine Integrable.mono (hF_int R hR) ((Continuous.aestronglyMeasurable (by fun_prop)).mul
            (hF_int R hR).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hφ_nonneg t ht.1.le).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hφ_nonneg t ht.1.le).2
        rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_sub hint1 hint2,
          integral_const_mul]
      have hrhs : ∫ s, (∫ t, K (t, s) ∂μ) ∂μ =
          ∫ s in Set.Ioc (0 : ℝ) R, (φ' s : ℂ) * H s :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          have hK_eq : (fun t : ℝ ↦ K (t, s)) =
              (Set.Iio s).indicator (fun t ↦ F t * (φ' s : ℂ)) := by
            ext t
            by_cases hts : t < s <;> simp [K, hts]
          rw [hK_eq, integral_indicator measurableSet_Iio]
          dsimp only [μ]
          rw [Measure.restrict_restrict measurableSet_Iio]
          have hinter : Set.Iio s ∩ Set.Ioc (0 : ℝ) R = Set.Ioo (0 : ℝ) s := by
            ext t
            simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
            exact ⟨fun ⟨hts, ht0, _⟩ ↦ ⟨ht0, hts⟩,
              fun ⟨ht0, hts⟩ ↦ ⟨hts, ht0, hts.le.trans hs.2⟩⟩
          rw [hinter, integral_mul_const, ← integral_Ioc_eq_integral_Ioo]
          dsimp only [H]
          ring
      rw [hlhs, hrhs] at hswap
      have hG_int_R : IntegrableOn (fun s : ℝ ↦ (φ' s : ℂ) * G s) (Set.Ioc (0 : ℝ) R) :=
        htail_int.mono_set Set.Ioc_subset_Ioi_self
      have hL_int_R : IntegrableOn (fun s : ℝ ↦ (φ' s : ℂ) * L) (Set.Ioc (0 : ℝ) R) :=
        ((Continuous.integrableOn_Ioc (f := fun s : ℝ ↦ (φ' s : ℂ)) (by fun_prop))).mul_const L
      have hH_int_R : IntegrableOn (fun s : ℝ ↦ (φ' s : ℂ) * H s) (Set.Ioc (0 : ℝ) R) := by
        have hrew : (fun s : ℝ ↦ (φ' s : ℂ) * H s) =
            fun s : ℝ ↦ (φ' s : ℂ) * L - (φ' s : ℂ) * G s := by
          ext s; dsimp only [G]; ring
        rw [hrew]
        exact hL_int_R.sub hG_int_R
      have hsum_L : ∫ s in Set.Ioc (0 : ℝ) R, (φ' s : ℂ) * L = (φ R : ℂ) * L := by
        have hofReal : ∫ s in Set.Ioc (0 : ℝ) R, (φ' s : ℂ) =
            ((∫ s in Set.Ioc (0 : ℝ) R, φ' s : ℝ) : ℂ) := integral_ofReal
        rw [integral_mul_const, hofReal, hφ'_int_Ioc 0 R hR.le, hφ0, sub_zero]
      have hsplit : ∫ s in Set.Ioc (0 : ℝ) R, (φ' s : ℂ) * G s =
          (φ R : ℂ) * L - ∫ s in Set.Ioc (0 : ℝ) R, (φ' s : ℂ) * H s := by
        have hrew : (fun s : ℝ ↦ (φ' s : ℂ) * G s) =
            fun s : ℝ ↦ (φ' s : ℂ) * L - (φ' s : ℂ) * H s := by
          ext s; dsimp only [G]; ring
        rw [hrew, integral_sub hL_int_R hH_int_R, hsum_L]
      have hmain : ∫ t in Set.Ioc (0 : ℝ) R, (φ t : ℂ) * F t =
          (φ R : ℂ) * H R - ∫ s in Set.Ioc (0 : ℝ) R, (φ' s : ℂ) * H s := by
        rw [← hswap]
        ring
      rw [hmain, hsplit]
      dsimp only [G]
      ring
    have hφ_tend : Tendsto (fun R : ℝ ↦ -(φ R : ℂ)) atTop (𝓝 (-1 : ℂ)) := by
      have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp (-h * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hh) tendsto_id)
      have hsub1 : Tendsto (fun R : ℝ ↦ (1 - Real.exp (-h * R)) ^ n) atTop (𝓝 ((1 - 0) ^ n)) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).pow n
      simp only [sub_zero, one_pow] at hsub1
      exact hsub1.ofReal.neg
    have hrhs_tend : Tendsto (fun R : ℝ ↦ -(φ R : ℂ) * G R +
        ∫ s in Set.Ioc (0 : ℝ) R, (φ' s : ℂ) * G s) atTop
        (𝓝 ((-1 : ℂ) * 0 + ∫ s in Set.Ioi (0 : ℝ), (φ' s : ℂ) * G s)) := by
      refine (hφ_tend.mul hG_tend).add ?_
      refine Tendsto.congr' ?_ (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) htail_int tendsto_id)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact intervalIntegral.integral_of_le hR
    simp only [mul_zero, zero_add] at hrhs_tend
    have hlhs_tend : Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, (φ t : ℂ) * F t) atTop
        (𝓝 (∫ s in Set.Ioi (0 : ℝ), (φ' s : ℂ) * G s)) := by
      refine Tendsto.congr' ?_ hrhs_tend
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact (hfubini R hR).symm
    have hlem1 := lemma1_forwardDiff_laplace_cond (g := m) (f := laplaceCondIntegral m)
      (fun _ _ ↦ rfl) n hh hz
    have hsign_eq : (fun R : ℝ ↦
        ∫ t in Set.Ioc (0 : ℝ) R,
          Complex.exp (-z * (t : ℂ)) * (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n * m t) =
        fun R : ℝ ↦ (-1 : ℂ) ^ n * ∫ t in Set.Ioc (0 : ℝ) R, (φ t : ℂ) * F t := by
      ext R
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      have hsub :
          Complex.exp (-(h : ℂ) * (t : ℂ)) - 1 =
            (-1 : ℂ) * ((1 - Real.exp (-h * t) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp]
        push_cast
        ring
      dsimp only [φ, F]
      rw [hsub, mul_pow]
      push_cast
      ring
    rw [hsign_eq] at hlem1
    exact ⟨htail_int, tendsto_nhds_unique hlem1 (tendsto_const_nhds.mul hlhs_tend)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hG_tend (ε / 2) (half_pos hε)
  let T : ℝ := max 1 T₀
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hG_tail : ∀ s ∈ Set.Ioi T, ‖G s‖ ≤ ε / 2 := fun s hs ↦ by
    have hsT : T₀ ≤ s := (le_max_right _ _).trans (Set.mem_Ioi.mp hs).le
    simpa [Complex.dist_eq, sub_zero] using (hT₀ s hsT).le
  have hbase_lt : 1 - Real.exp (-h * T) < 1 := by linarith [Real.exp_pos (-h * T)]
  have hbase_nn : 0 ≤ 1 - Real.exp (-h * T) := by
    linarith [Real.exp_le_one_iff.mpr (by nlinarith : -h * T ≤ 0)]
  have hpow_tend : Tendsto (fun n : ℕ ↦ B * (1 - Real.exp (-h * T)) ^ n) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hbase_nn hbase_lt)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpow_tend (ε / 2) (half_pos hε)
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
  have hnN : N₀ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨htail_int, heq⟩ := hformula n hn1
  let φ : ℝ → ℝ := fun t ↦ (1 - Real.exp (-h * t)) ^ n
  let φ' : ℝ → ℝ := fun t ↦ (n : ℝ) * h * Real.exp (-h * t) * (1 - Real.exp (-h * t)) ^ (n - 1)
  change IntegrableOn (fun s : ℝ ↦ (φ' s : ℂ) * G s) (Set.Ioi (0 : ℝ)) at htail_int
  change forwardDiff h n (laplaceCondIntegral m) z =
    (-1 : ℂ) ^ n * ∫ s in Set.Ioi (0 : ℝ), (φ' s : ℂ) * G s at heq
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    simp [zero_pow (Nat.one_le_iff_ne_zero.mp hn1)]
  have hφ'_nonneg : ∀ s ≥ (0 : ℝ), 0 ≤ φ' s := fun s hs ↦ by
    have h0 : 0 ≤ 1 - Real.exp (-h * s) := by
      linarith [Real.exp_le_one_iff.mpr (by nlinarith : -h * s ≤ 0)]
    dsimp only [φ']
    positivity
  have hφ'_int_Ioc : ∀ t R : ℝ, t ≤ R → ∫ s in Set.Ioc t R, φ' s = φ R - φ t := fun t R htR ↦ by
    rw [← intervalIntegral.integral_of_le htR]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hasDerivAt_one_sub_exp_pow s) (Continuous.intervalIntegrable (by fun_prop) t R)
  have hφ'_int_Ioi : IntegrableOn φ' (Set.Ioi (0 : ℝ)) := by
    have hexp_int :
        Integrable (fun s : ℝ ↦ ((n : ℝ) * h) * Real.exp (-h * s))
          (volume.restrict (Set.Ioi (0 : ℝ))) := by
      simpa [mul_assoc] using
        ((integrableOn_exp_mul_Ioi (a := -h) (by linarith) 0).const_mul ((n : ℝ) * h))
    refine hexp_int.mono (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := (Set.mem_Ioi.mp hs).le
    have hle1 : (1 - Real.exp (-h * s)) ^ (n - 1) ≤ 1 := by
      have h0 : 0 ≤ 1 - Real.exp (-h * s) := by
        linarith [Real.exp_le_one_iff.mpr (by nlinarith : -h * s ≤ 0)]
      have h1 : 1 - Real.exp (-h * s) ≤ 1 := by linarith [Real.exp_pos (-h * s)]
      exact pow_le_one₀ h0 h1
    rw [Real.norm_of_nonneg (hφ'_nonneg s hs0), Real.norm_of_nonneg (by positivity)]
    calc (n : ℝ) * h * Real.exp (-h * s) * (1 - Real.exp (-h * s)) ^ (n - 1)
        ≤ (n : ℝ) * h * Real.exp (-h * s) * 1 := by gcongr
      _ = (n : ℝ) * h * Real.exp (-h * s) := mul_one _
  have hφ'_total : ∫ s in Set.Ioi (0 : ℝ), φ' s = 1 := by
    have htend : Tendsto (fun R : ℝ ↦ ∫ s in Set.Ioc (0 : ℝ) R, φ' s) atTop
        (𝓝 (∫ s in Set.Ioi (0 : ℝ), φ' s)) := by
      refine Tendsto.congr' ?_
        (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hφ'_int_Ioi tendsto_id)
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact intervalIntegral.integral_of_le hR
    have htend2 : Tendsto (fun R : ℝ ↦ φ R) atTop (𝓝 1) := by
      have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp (-h * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hh) tendsto_id)
      simpa [φ] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).pow n
    have htend' : Tendsto (fun R : ℝ ↦ ∫ s in Set.Ioc (0 : ℝ) R, φ' s) atTop (𝓝 1) := by
      refine Tendsto.congr' ?_ htend2
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      rw [hφ'_int_Ioc 0 R hR, hφ0, sub_zero]
    exact tendsto_nhds_unique htend htend'
  have hnorm_le : ‖forwardDiff h n (laplaceCondIntegral m) z‖ ≤
      ∫ s in Set.Ioi (0 : ℝ), φ' s * ‖G s‖ := by
    rw [heq, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ'_nonneg s (Set.mem_Ioi.mp hs).le)]
  have hnormG_int : IntegrableOn (fun s : ℝ ↦ φ' s * ‖G s‖) (Set.Ioi (0 : ℝ)) := by
    refine (hφ'_int_Ioi.const_mul B).mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul hG_aesm.norm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg (hφ'_nonneg s (Set.mem_Ioi.mp hs).le) (norm_nonneg _))]
    calc φ' s * ‖G s‖ ≤ φ' s * B :=
          mul_le_mul_of_nonneg_left (hG_bound s hs) (hφ'_nonneg s (Set.mem_Ioi.mp hs).le)
      _ = B * φ' s := mul_comm _ _
  have hsplit_int : ∫ s in Set.Ioi (0 : ℝ), φ' s * ‖G s‖ =
      (∫ s in Set.Ioc (0 : ℝ) T, φ' s * ‖G s‖) + (∫ s in Set.Ioi T, φ' s * ‖G s‖) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hT_pos.le, setIntegral_union Set.Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hnormG_int.mono_set Set.Ioc_subset_Ioi_self)
      (hnormG_int.mono_set (Set.Ioi_subset_Ioi hT_pos.le))]
  have hpart1 : ∫ s in Set.Ioc (0 : ℝ) T, φ' s * ‖G s‖ ≤ B * (1 - Real.exp (-h * T)) ^ n := by
    calc ∫ s in Set.Ioc (0 : ℝ) T, φ' s * ‖G s‖
        ≤ ∫ s in Set.Ioc (0 : ℝ) T, B * φ' s := by
          refine setIntegral_mono_on (hnormG_int.mono_set Set.Ioc_subset_Ioi_self)
            ((hφ'_int_Ioi.mono_set Set.Ioc_subset_Ioi_self).const_mul B) measurableSet_Ioc
            fun s hs ↦ ?_
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left (hG_bound s (Set.Ioc_subset_Ioi_self hs))
            (hφ'_nonneg s hs.1.le)
      _ = B * ∫ s in Set.Ioc (0 : ℝ) T, φ' s := integral_const_mul _ _
      _ = B * (1 - Real.exp (-h * T)) ^ n := by
          rw [hφ'_int_Ioc 0 T hT_pos.le, hφ0, sub_zero]
  have hpart1_lt : B * (1 - Real.exp (-h * T)) ^ n < ε / 2 := by
    have hd := hN₀ n hnN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hB0 (pow_nonneg hbase_nn n))] at hd
    exact hd
  have hpart2 : ∫ s in Set.Ioi T, φ' s * ‖G s‖ ≤ ε / 2 := by
    have hsub_int : IntegrableOn φ' (Set.Ioi T) :=
      hφ'_int_Ioi.mono_set (Set.Ioi_subset_Ioi hT_pos.le)
    calc ∫ s in Set.Ioi T, φ' s * ‖G s‖
        ≤ ∫ s in Set.Ioi T, (ε / 2) * φ' s := by
          refine setIntegral_mono_on (hnormG_int.mono_set (Set.Ioi_subset_Ioi hT_pos.le))
            (hsub_int.const_mul (ε / 2)) measurableSet_Ioi fun s hs ↦ ?_
          rw [mul_comm (ε / 2)]
          exact mul_le_mul_of_nonneg_left (hG_tail s hs)
            (hφ'_nonneg s (hT_pos.le.trans (Set.mem_Ioi.mp hs).le))
      _ = (ε / 2) * ∫ s in Set.Ioi T, φ' s := integral_const_mul _ _
      _ ≤ (ε / 2) * ∫ s in Set.Ioi (0 : ℝ), φ' s := by
          refine mul_le_mul_of_nonneg_left ?_ (half_pos hε).le
          refine setIntegral_mono_set hφ'_int_Ioi ?_
            (Eventually.of_forall (Set.Ioi_subset_Ioi hT_pos.le))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
          exact hφ'_nonneg s (Set.mem_Ioi.mp hs).le
      _ = ε / 2 := by rw [hφ'_total, mul_one]
  rw [Complex.dist_eq, sub_zero]
  calc ‖forwardDiff h n (laplaceCondIntegral m) z‖
      ≤ (∫ s in Set.Ioc (0 : ℝ) T, φ' s * ‖G s‖) + (∫ s in Set.Ioi T, φ' s * ‖G s‖) :=
        hnorm_le.trans_eq hsplit_int
    _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hpart1.trans_lt hpart1_lt) hpart2
    _ = ε := add_halves ε

/-! ### Theorem 1, conditional extension, Proposition 1, and Corollary 1 -/

/-- If $T \in \mathcal{D}'(\mathbb{R}, \mathbb{C})$ is a finite linear combination of locally
integrable functions and Dirac derivatives $\delta^{(m)}(t - a)$ with $a \ge 0$, $f$ agrees with
$\mathcal{L}[T]$ on $\mathcal{A}_L(T)$, $z \in \mathcal{A}_L(T)$, and $h > 0$, then
$\lim_{n \to \infty} \Delta_h^n[f](z) = 0$. -/
theorem theorem1_forwardDiff_tendsto_zero
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {f : ℂ → ℂ}
    (hT : IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T)
    (hf : ∀ w ∈ laplaceDistAbsConvSet T, f w = laplaceDistTransform T w)
    {z : ℂ} (hz : z ∈ laplaceDistAbsConvSet T) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ forwardDiff h n f z) atTop (𝓝 0) := by
  obtain ⟨m, s, b, hm, hs, hdecomp⟩ := exists_reduced_laplaceSingularDecomp hT
  have hset : laplaceDistAbsConvSet T = laplaceAbsConvSet m :=
    laplaceDistAbsConvSet_eq_of_decomp hm hdecomp
  have hzm : z ∈ laplaceAbsConvSet m := hset ▸ hz
  have hmem : ∀ k : ℕ, z + (k : ℂ) * (h : ℂ) ∈ laplaceDistAbsConvSet T := fun k ↦ by
    rw [hset]
    refine laplaceAbsConvSet_mono_re hzm ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero, le_add_iff_nonneg_right]
    positivity
  have hrew : (fun n : ℕ ↦ forwardDiff h n f z) = fun n : ℕ ↦
      forwardDiff h n (laplaceFunc m) z +
        ∑ r ∈ s, b r * forwardDiff h n (fun w ↦ w ^ r.2 * Complex.exp (-(r.1 : ℂ) * w)) z := by
    ext n
    have hcongr : forwardDiff h n f z = forwardDiff h n (laplaceDistTransform T) z :=
      forwardDiff_congr fun k _ ↦ hf _ (hmem k)
    have hdecomp_fn : laplaceDistTransform T =
        laplaceFunc m + fun w ↦ ∑ r ∈ s, b r * (w ^ r.2 * Complex.exp (-(r.1 : ℂ) * w)) := by
      ext w
      rw [Pi.add_apply, laplaceDistTransform_eq_of_decomp hm hdecomp w]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hcongr, hdecomp_fn, forwardDiff_add, forwardDiff_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ forwardDiff_const_mul h n (b r) _ z
  rw [hrew]
  simpa using (tendsto_forwardDiff_laplaceFunc_zero hzm hh).add
    (tendsto_forwardDiff_singular_sum_zero (fun p hp ↦ Set.mem_Ici.mp (hs p hp)) z hh)

/-- If $T \in \mathcal{D}'(\mathbb{R}, \mathbb{C})$ is a finite linear combination of locally
integrable functions and Dirac derivatives $\delta^{(m)}(t - a)$ with $a \ge 0$, $f$ agrees with
the conditional distributional Laplace transform on $\mathcal{C}_L(T)$, $z \in \mathcal{C}_L(T)$,
and $h > 0$, then $\lim_{n \to \infty} \Delta_h^n[f](z) = 0$. -/
theorem theorem1_forwardDiff_tendsto_zero_of_cond
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {f : ℂ → ℂ}
    (hT : IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T)
    (hf : ∀ w ∈ laplaceDistCondConvSet T, f w = laplaceDistCondTransform T w)
    {z : ℂ} (hz : z ∈ laplaceDistCondConvSet T) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ forwardDiff h n f z) atTop (𝓝 0) := by
  obtain ⟨m, s, b, hm, hs, hdecomp⟩ := exists_reduced_laplaceSingularDecomp hT
  have hset : laplaceDistCondConvSet T = laplaceCondConvSet m :=
    laplaceDistCondConvSet_eq_of_decomp hm hdecomp
  have hzm : z ∈ laplaceCondConvSet m := hset ▸ hz
  have hmem : ∀ k : ℕ, z + (k : ℂ) * (h : ℂ) ∈ laplaceDistCondConvSet T := fun k ↦ by
    rcases k with _ | k
    · simpa using hz
    · have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) * h := by positivity
      simpa [Nat.cast_add, Nat.cast_one, Complex.ofReal_mul] using
        laplaceDistCondConvSet_add_pos hz hk_pos
  have hrew : (fun n : ℕ ↦ forwardDiff h n f z) = fun n : ℕ ↦
      forwardDiff h n (laplaceCondIntegral m) z +
        ∑ r ∈ s, b r * forwardDiff h n (fun w ↦ w ^ r.2 * Complex.exp (-(r.1 : ℂ) * w)) z := by
    ext n
    have hcongr : forwardDiff h n f z = forwardDiff h n (laplaceDistCondTransform T) z :=
      forwardDiff_congr fun k _ ↦ hf _ (hmem k)
    have hdecomp_fn : laplaceDistCondTransform T =
        laplaceCondIntegral m +
          fun w ↦ ∑ r ∈ s, b r * (w ^ r.2 * Complex.exp (-(r.1 : ℂ) * w)) := by
      ext w
      rw [Pi.add_apply, laplaceDistCondTransform_eq_of_decomp hm hdecomp w]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    rw [hcongr, hdecomp_fn, forwardDiff_add, forwardDiff_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ forwardDiff_const_mul h n (b r) _ z
  rw [hrew]
  simpa using (tendsto_forwardDiff_laplaceCondIntegral_zero hzm hh).add
    (tendsto_forwardDiff_singular_sum_zero (fun p hp ↦ Set.mem_Ici.mp (hs p hp)) z hh)

/-- If $T \in \mathcal{D}'(\mathbb{R}, \mathbb{C})$ decomposes into locally integrable functions and
Dirac derivatives $\delta^{(m)}(t - a)$ with $a \ge 0$, $f$ agrees with $\mathcal{L}[T]$ on
$\mathcal{A}_L(T)$, $z \in \mathcal{A}_L(T)$, and $h > 0$, then
$\lim_{n \to \infty} \Delta_h^n[f](z) = 0$. -/
theorem prop1_forwardDiff_tendsto_zero
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {f : ℂ → ℂ}
    (hT : IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T)
    (hf : ∀ w ∈ laplaceDistAbsConvSet T, f w = laplaceDistTransform T w)
    {z : ℂ} (hz : z ∈ laplaceDistAbsConvSet T) {h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ ↦ forwardDiff h n f z) atTop (𝓝 0) :=
  theorem1_forwardDiff_tendsto_zero hT hf hz hh

/-- Backward difference convergence to zero $\lim_{n \to \infty} \nabla_h^n[f](z) = 0$ under
reflection $f(t) = g(-t)$ when $g$ agrees with $\mathcal{L}[T]$ on $\mathcal{A}_L(T)$ for $T$
supported in $[0, \infty)$, $-z \in \mathcal{A}_L(T)$, and $h > 0$. -/
theorem corollary1_backwardDiff_tendsto_zero
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {g f : ℂ → ℂ}
    (hT : IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T)
    (hg : ∀ w ∈ laplaceDistAbsConvSet T, g w = laplaceDistTransform T w)
    {z : ℂ} (hz : -z ∈ laplaceDistAbsConvSet T) {h : ℝ} (hh : 0 < h)
    (hf : ∀ t : ℂ, f t = g (-t)) :
    Tendsto (fun n : ℕ ↦ backwardDiff h n f z) atTop (𝓝 0) := by
  have hmain := theorem1_forwardDiff_tendsto_zero hT hg hz hh
  have hcongr : (fun n : ℕ ↦ forwardDiff h n (fun w ↦ f (-w)) (-z)) =
      fun n : ℕ ↦ forwardDiff h n g (-z) := by
    ext n
    refine forwardDiff_congr fun k _ ↦ ?_
    simp [hf]
  rw [tendsto_zero_iff_norm_tendsto_zero] at hmain ⊢
  refine hmain.congr fun n ↦ ?_
  rw [backwardDiff_eq_forwardDiff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    congrFun hcongr n]

/-! ### Non-vacuity, sharpness witnesses, and Remark 1 erratum -/

/-- Non-vacuity witness for forward difference convergence of Laplace transforms: explicit
distribution $T = e^{-t}\mathbf{1}_{t \ge 0} + \delta'(t)$ with $0 \in \mathcal{A}_L(T)$ and
$\mathcal{L}[T](w) = (w + 1)^{-1} + w$ on $\mathcal{A}_L(T)$. -/
theorem nonvacuity_theorem1 :
    IsLaplaceSingularDecomp (Set.Ici (0 : ℝ))
      (funcDist (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) + diracDerivDist 1 0) ∧
      (0 : ℂ) ∈ laplaceDistAbsConvSet
        (funcDist (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) + diracDerivDist 1 0) ∧
      (∀ w ∈ laplaceDistAbsConvSet
        (funcDist (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) + diracDerivDist 1 0),
        (w + 1)⁻¹ + w =
          laplaceDistTransform
            (funcDist (fun t : ℝ ↦ Complex.exp (-(t : ℂ))) + diracDerivDist 1 0) w) ∧
      Tendsto (fun n : ℕ ↦ forwardDiff 1 n (fun z : ℂ ↦ (z + 1)⁻¹ + z) 0) atTop (𝓝 0) := by
  let m : ℝ → ℂ := fun t ↦ Complex.exp (-(t : ℂ))
  let T : 𝓓'((⊤ : Opens ℝ), ℂ) := funcDist m + diracDerivDist 1 0
  have hm : LocallyIntegrable m := (by fun_prop : Continuous m).locallyIntegrable
  have hdecomp : T = funcDist m + ∑ p ∈ ({(0, 1)} : Finset (ℝ × ℕ)),
      (fun _ : ℝ × ℕ ↦ (1 : ℂ)) p • diracDerivDist p.2 p.1 := by
    simp [T]
  have hT : IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T :=
    isLaplaceSingularDecomp_of_reduced hm (fun p hp ↦ by
      simp only [Finset.mem_singleton] at hp; rw [hp]; exact Set.mem_Ici.mpr le_rfl) hdecomp
  have hset : laplaceDistAbsConvSet T = laplaceAbsConvSet m :=
    laplaceDistAbsConvSet_eq_of_decomp hm hdecomp
  have h0 : (0 : ℂ) ∈ laplaceDistAbsConvSet T := by
    rw [hset, mem_laplaceAbsConvSet_iff]
    simpa [m] using integrableOn_exp_mul_complex_Ioi (a := (-1 : ℂ)) (by simp) 0
  have hf : ∀ w ∈ laplaceDistAbsConvSet T, (w + 1)⁻¹ + w = laplaceDistTransform T w := by
    intro w hw
    rw [hset, mem_laplaceAbsConvSet_iff] at hw
    have hre : 0 < (w + 1).re := by
      by_contra hle
      push Not at hle
      have hge1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi (0 : ℝ)) := by
        refine hw.norm.mono (aestronglyMeasurable_const) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have hexp : Complex.exp (-w * (t : ℂ)) * m t = Complex.exp (-(w + 1) * (t : ℂ)) := by
          dsimp only [m]; rw [← Complex.exp_add]; congr 1; ring
        rw [hexp, Complex.norm_exp, Real.norm_of_nonneg zero_le_one,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        have harg : (-(w + 1) * (t : ℂ)).re = -(w + 1).re * t := by
          simp [Complex.mul_re]
        rw [harg, Real.one_le_exp_iff]
        nlinarith [(Set.mem_Ioi.mp ht).le]
      have hfin : IsFiniteMeasure (volume.restrict (Set.Ioi (0 : ℝ))) :=
        (integrable_const_iff.mp hge1).resolve_left one_ne_zero
      have hvol : volume (Set.Ioi (0 : ℝ)) < ⊤ := by
        simpa [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top
      simp [Real.volume_Ioi] at hvol
    have hint : laplaceFunc m w = (w + 1)⁻¹ := by
      rw [laplaceFunc_apply]
      have heq : (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * m t) =
          fun t : ℝ ↦ Complex.exp (-(w + 1) * (t : ℂ)) := by
        ext t; dsimp only [m]; rw [← Complex.exp_add]; congr 1; ring
      have ha_re : (-(w + 1)).re < 0 := by simpa using neg_lt_zero.mpr hre
      have hne : w + 1 ≠ 0 := fun h0 ↦ by
        rw [h0, Complex.zero_re] at hre
        exact lt_irrefl _ hre
      rw [heq, integral_exp_mul_complex_Ioi ha_re 0]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      field_simp [hne]
    rw [laplaceDistTransform_eq_of_decomp hm hdecomp w, hint]
    simp [Finset.sum_singleton]
  exact ⟨hT, h0, hf, theorem1_forwardDiff_tendsto_zero hT hf h0 zero_lt_one⟩

/-- **Sharpness witness (`a < 0`)**: For $T = \delta(t + 1)$, which has singular support at
$c = -1 < 0$, $\mathcal{L}[T](z) = e^z$ satisfies
$\Delta_1^n[e^{\cdot}](0) = (e - 1)^n \not\to 0$. -/
theorem sharpness_neg_dirac_diverges :
    (0 : ℂ) ∈ laplaceDistAbsConvSet (diracDerivDist 0 (-1)) ∧
      (∀ w ∈ laplaceDistAbsConvSet (diracDerivDist 0 (-1)),
        Complex.exp w = laplaceDistTransform (diracDerivDist 0 (-1)) w) ∧
      ¬ Tendsto (fun n : ℕ ↦ forwardDiff 1 n Complex.exp 0) atTop (𝓝 0) := by
  refine ⟨by rw [laplaceDistAbsConvSet_diracDerivDist]; trivial, fun w _ ↦ ?_, fun htend ↦ ?_⟩
  · rw [laplaceDistTransform_diracDerivDist]; simp
  · have hcongr : (fun n : ℕ ↦ forwardDiff 1 n Complex.exp 0) =
        fun n : ℕ ↦ (Complex.exp 1 - 1) ^ n := by
      ext n
      simpa using forwardDiff_cexp 1 n 1 0
    rw [hcongr] at htend
    have hgt1 : 1 < ‖Complex.exp 1 - 1‖ := by
      have hcast : Complex.exp 1 - 1 = ((Real.exp 1 - 1 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_one]
      have hexp : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have hlim1 : Tendsto (fun n : ℕ ↦ ‖(Complex.exp 1 - 1) ^ n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp htend
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim1 1 zero_lt_one
    have hge1 : 1 ≤ ‖(Complex.exp 1 - 1) ^ N‖ := by
      rw [norm_pow]
      exact one_le_pow₀ hgt1.le
    have hlt1 : ‖(Complex.exp 1 - 1) ^ N‖ < 1 := by simpa [Real.dist_eq] using hN N le_rfl
    linarith

/-- Piecewise alternating step function $g(t) = (-1)^{\lfloor t \rfloor} / (\lfloor t \rfloor + 1)$
for $t \ge 0$, demonstrating $\mathcal{A}_L \subsetneq \mathcal{C}_L$. -/
noncomputable def alternatingHarmonicStep (t : ℝ) : ℂ :=
  if 0 ≤ t then (-1 : ℂ) ^ ⌊t⌋₊ / ((⌊t⌋₊ : ℂ) + 1) else 0

lemma alternatingHarmonicStep_def :
    alternatingHarmonicStep =
      fun t : ℝ ↦ if 0 ≤ t then (-1 : ℂ) ^ ⌊t⌋₊ / ((⌊t⌋₊ : ℂ) + 1) else 0 := (rfl)

@[simp, grind =]
lemma alternatingHarmonicStep_apply (t : ℝ) :
    alternatingHarmonicStep t =
      if 0 ≤ t then (-1 : ℂ) ^ ⌊t⌋₊ / ((⌊t⌋₊ : ℂ) + 1) else 0 := (rfl)

private lemma tendsto_alternating_harmonic :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1))
      atTop (𝓝 (Real.log 2)) := by
  have hlog : ∫ x in (0 : ℝ)..1, (1 + x)⁻¹ = Real.log 2 := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + x)⁻¹ x := fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx
      simpa [one_div] using ((hasDerivAt_id' x).const_add 1).log (by linarith [hx.1])
    have hcont : ContinuousOn (fun x : ℝ ↦ (1 + x)⁻¹) (Set.uIcc 0 1) := by
      refine ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hx
      linarith [hx.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    norm_num
  have hbound : ∀ N : ℕ,
      |∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1) - Real.log 2| ≤ 1 / ((N : ℝ) + 1) := by
    intro N
    have hpow : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, (-x) ^ k = (-1 : ℝ) ^ k / ((k : ℝ) + 1) := fun k ↦ by
      have heq : (fun x : ℝ ↦ (-x) ^ k) = fun x : ℝ ↦ (-1 : ℝ) ^ k * x ^ k := by
        ext x; rw [← mul_pow]; ring
      rw [heq, intervalIntegral.integral_const_mul, integral_pow]
      ring
    have hsum_int : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1) =
        ∫ x in (0 : ℝ)..1, ∑ k ∈ Finset.range N, (-x) ^ k := by
      simp_rw [← hpow]
      exact (intervalIntegral.integral_finsetSum fun k _ ↦
        (Continuous.intervalIntegrable (by fun_prop) 0 1)).symm
    have hdiff_int : ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1) - Real.log 2 =
        ∫ x in (0 : ℝ)..1, ((-x) ^ N / (1 + x)) * (-1) := by
      rw [hsum_int, ← hlog, ← intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by fun_prop) 0 1) ?_]
      · refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (-1 : ℝ))] with x hx _
        rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
        have hne : -x ≠ 1 := fun heq ↦ hx (by linarith)
        rw [geom_sum_eq hne]
        have hden : -x - 1 = -(1 + x) := by ring
        rw [hden]
        field_simp [show 1 + x ≠ 0 by intro h0; exact hx (by linarith)]
        ring
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by linarith [hx.1]
    have hint_le : |∫ x in (0 : ℝ)..1, ((-x) ^ N / (1 + x)) * (-1)| ≤
        ∫ x in (0 : ℝ)..1, x ^ N := by
      have h1 : IntervalIntegrable (fun x : ℝ ↦ ((-x) ^ N / (1 + x)) * (-1)) volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact ((ContinuousOn.pow (by fun_prop) N).div₀ (by fun_prop)
          fun x hx ↦ by linarith [hx.1]).mul continuousOn_const
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      refine intervalIntegral.integral_mono_on zero_le_one h1.norm
        (Continuous.intervalIntegrable (by fun_prop) 0 1) fun x hx ↦ ?_
      have hx0 : 0 ≤ x := hx.1
      have hden1 : 1 ≤ 1 + x := by linarith
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_one, mul_one, abs_div, abs_pow, abs_neg,
        abs_of_nonneg hx0, abs_of_nonneg (by positivity)]
      exact div_le_self (pow_nonneg hx0 N) hden1
    have hxn : ∫ x in (0 : ℝ)..1, x ^ N = 1 / ((N : ℝ) + 1) := by
      rw [integral_pow]; norm_num
    rw [hdiff_int]
    exact hint_le.trans_eq hxn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  have h1 : 1 / ((N : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := by gcongr
  exact (hbound N).trans_lt (h1.trans_lt hN₀)

/-- **Sharpness witness (`A_L ⊊ C_L`)**: `alternatingHarmonicStep` satisfies
$0 \in \mathcal{C}_L(g)$ while $0 \notin \mathcal{A}_L(g)$. -/
theorem sharpness_cond_not_abs_conv :
    (0 : ℂ) ∈ laplaceCondConvSet alternatingHarmonicStep ∧
      (0 : ℂ) ∉ laplaceAbsConvSet alternatingHarmonicStep := by
  have hmeas : Measurable alternatingHarmonicStep := by
    rw [alternatingHarmonicStep_def]
    refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
    exact (measurable_of_countable (fun k : ℕ ↦ (-1 : ℂ) ^ k / ((k : ℂ) + 1))).comp
      (Nat.measurable_floor (R := ℝ))
  have hnorm_le : ∀ t : ℝ, ‖alternatingHarmonicStep t‖ ≤ 1 := fun t ↦ by
    rw [alternatingHarmonicStep_apply]
    split_ifs with ht
    · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
      have hcast : ((⌊t⌋₊ : ℂ) + 1) = ((((⌊t⌋₊ : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) ⌊t⌋₊]) (by positivity)
    · simp
  have hint_ab : ∀ a b : ℝ, IntervalIntegrable alternatingHarmonicStep volume a b := fun a b ↦
    intervalIntegrable_iff.mpr <|
      Measure.integrableOn_of_bounded (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
        hmeas.aestronglyMeasurable (Eventually.of_forall hnorm_le)
  have hcell : ∀ k : ℕ,
      ∫ t in (k : ℝ)..((k : ℝ) + 1), alternatingHarmonicStep t =
        (-1 : ℂ) ^ k / ((k : ℂ) + 1) := fun k ↦ by
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k : ℝ) + 1) →
        alternatingHarmonicStep t = (-1 : ℂ) ^ k / ((k : ℂ) + 1) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton ((k : ℝ) + 1))] with t hne ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1.le
      have hlt : t < (k : ℝ) + 1 := lt_of_le_of_ne ht.2 hne
      have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff ht0).mpr ⟨ht.1.le, hlt⟩
      rw [alternatingHarmonicStep_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h), hfl]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
      add_sub_cancel_left]
    simp
  have hcond_Ioc : ∀ R > (0 : ℝ),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-0 * (t : ℂ)) * alternatingHarmonicStep t)
        (Set.Ioc (0 : ℝ) R) := fun R hR ↦ by
    have hsimp : (fun t : ℝ ↦ Complex.exp (-0 * (t : ℂ)) * alternatingHarmonicStep t) =
        alternatingHarmonicStep := by ext t; simp
    rw [hsimp]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).mp (hint_ab 0 R)
  have hsplit_R : ∀ R ≥ (0 : ℝ),
      ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-0 * (t : ℂ)) * alternatingHarmonicStep t =
        (∑ k ∈ Finset.range ⌊R⌋₊, (-1 : ℂ) ^ k / ((k : ℂ) + 1)) +
          ∫ t in (⌊R⌋₊ : ℝ)..R, alternatingHarmonicStep t := by
    intro R hR
    have hsimp : (fun t : ℝ ↦ Complex.exp (-0 * (t : ℂ)) * alternatingHarmonicStep t) =
        alternatingHarmonicStep := by ext t; simp
    rw [hsimp, ← intervalIntegral.integral_of_le hR]
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
      (f := alternatingHarmonicStep) (n := ⌊R⌋₊) fun k _ ↦ by
        simpa using hint_ab (k : ℝ) ((k + 1 : ℕ) : ℝ)
    rw [Nat.cast_zero] at hadj
    have hcell' : ∑ k ∈ Finset.range ⌊R⌋₊, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
        alternatingHarmonicStep t = ∑ k ∈ Finset.range ⌊R⌋₊, (-1 : ℂ) ^ k / ((k : ℂ) + 1) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; exact hcell k
    have hsplit_int : ∫ t in (0 : ℝ)..R, alternatingHarmonicStep t =
        (∫ t in (0 : ℝ)..(⌊R⌋₊ : ℝ), alternatingHarmonicStep t) +
          ∫ t in (⌊R⌋₊ : ℝ)..R, alternatingHarmonicStep t :=
      (intervalIntegral.integral_add_adjacent_intervals (hint_ab 0 ⌊R⌋₊) (hint_ab ⌊R⌋₊ R)).symm
    rw [hsplit_int, ← hadj, hcell']
  have hfloor_tend : Tendsto (fun R : ℝ ↦ ((⌊R⌋₊ : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨N₀, fun R hR ↦ ?_⟩
    have hN0R : N₀ ≤ ⌊R⌋₊ := Nat.le_floor hR
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have hle : ((⌊R⌋₊ : ℝ) + 1)⁻¹ ≤ 1 / ((N₀ : ℝ) + 1) := by
      rw [one_div]; gcongr
    exact hle.trans_lt hN₀
  have htend_rem :
      Tendsto (fun R : ℝ ↦ ∫ t in (⌊R⌋₊ : ℝ)..R, alternatingHarmonicStep t) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hfloor_tend)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hle : (⌊R⌋₊ : ℝ) ≤ R := Nat.floor_le hR
    have hlt : R < (⌊R⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one R
    have hbound : ∀ t ∈ Set.Icc (⌊R⌋₊ : ℝ) R,
        ‖alternatingHarmonicStep t‖ ≤ ((⌊R⌋₊ : ℝ) + 1)⁻¹ := fun t ht ↦ by
      have ht0 : 0 ≤ t := (Nat.cast_nonneg _).trans ht.1
      have hfl : ⌊R⌋₊ ≤ ⌊t⌋₊ := Nat.le_floor ht.1
      rw [alternatingHarmonicStep_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h), norm_div,
        norm_pow, norm_neg, norm_one, one_pow]
      have hcast : ((⌊t⌋₊ : ℂ) + 1) = ((((⌊t⌋₊ : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div]
      gcongr
    calc ‖∫ t in (⌊R⌋₊ : ℝ)..R, alternatingHarmonicStep t‖
        ≤ ∫ t in (⌊R⌋₊ : ℝ)..R, ‖alternatingHarmonicStep t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
      _ ≤ ∫ _ in (⌊R⌋₊ : ℝ)..R, ((⌊R⌋₊ : ℝ) + 1)⁻¹ :=
          intervalIntegral.integral_mono_on hle (hint_ab ⌊R⌋₊ R).norm
            intervalIntegrable_const hbound
      _ = (R - (⌊R⌋₊ : ℝ)) * ((⌊R⌋₊ : ℝ) + 1)⁻¹ := by simp [smul_eq_mul]
      _ ≤ 1 * ((⌊R⌋₊ : ℝ) + 1)⁻¹ := by gcongr; linarith
      _ = ((⌊R⌋₊ : ℝ) + 1)⁻¹ := one_mul _
  have hsum_tend :
      Tendsto (fun R : ℝ ↦ ∑ k ∈ Finset.range ⌊R⌋₊, (-1 : ℂ) ^ k / ((k : ℂ) + 1))
        atTop (𝓝 ((Real.log 2 : ℝ) : ℂ)) := by
    have hcomp : Tendsto (fun N : ℕ ↦
        ((∑ k ∈ Finset.range N, (-1 : ℝ) ^ k / ((k : ℝ) + 1) : ℝ) : ℂ))
        atTop (𝓝 ((Real.log 2 : ℝ) : ℂ)) :=
      tendsto_alternating_harmonic.ofReal
    have hfloor_atTop : Tendsto (fun R : ℝ ↦ ⌊R⌋₊) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun R hR ↦ Nat.le_floor hR⟩
    refine (hcomp.comp hfloor_atTop).congr fun R ↦ ?_
    simp [Complex.ofReal_sum]
  have hmem : (0 : ℂ) ∈ laplaceCondConvSet alternatingHarmonicStep := by
    rw [mem_laplaceCondConvSet_iff]
    refine ⟨hcond_Ioc, ((Real.log 2 : ℝ) : ℂ), ?_⟩
    refine Tendsto.congr' ?_ (by simpa using hsum_tend.add htend_rem)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hsplit_R R hR).symm
  refine ⟨hmem, fun habs ↦ ?_⟩
  rw [mem_laplaceAbsConvSet_iff] at habs
  have habs' : IntegrableOn alternatingHarmonicStep (Set.Ioi (0 : ℝ)) := by
    refine habs.congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  have hcell_norm : ∀ k : ℕ,
      ∫ t in (k : ℝ)..((k : ℝ) + 1), ‖alternatingHarmonicStep t‖ = 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k : ℝ) + 1) →
        ‖alternatingHarmonicStep t‖ = 1 / ((k : ℝ) + 1) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton ((k : ℝ) + 1))] with t hne ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have ht0 : 0 ≤ t := (Nat.cast_nonneg k).trans ht.1.le
      have hlt : t < (k : ℝ) + 1 := lt_of_le_of_ne ht.2 hne
      have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff ht0).mpr ⟨ht.1.le, hlt⟩
      rw [alternatingHarmonicStep_apply, ite_eq_left_iff.mpr (fun h ↦ absurd ht0 h), hfl,
        norm_div, norm_pow, norm_neg, norm_one, one_pow]
      have hcast : ((k : ℂ) + 1) = ((((k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const,
      add_sub_cancel_left]
    simp
  have hbound_harm : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) ≤
        ∫ t in Set.Ioi (0 : ℝ), ‖alternatingHarmonicStep t‖ := fun N ↦ by
    have hsum_int : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) =
        ∫ t in Set.Ioc (0 : ℝ) (N : ℝ), ‖alternatingHarmonicStep t‖ := by
      have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ ↦ (k : ℝ))
        (f := fun t : ℝ ↦ ‖alternatingHarmonicStep t‖) (n := N) fun k _ ↦ by
          simpa using (hint_ab (k : ℝ) ((k + 1 : ℕ) : ℝ)).norm
      rw [Nat.cast_zero] at hadj
      have hcell' : ∑ k ∈ Finset.range N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
          ‖alternatingHarmonicStep t‖ = ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; exact hcell_norm k
      rw [← intervalIntegral.integral_of_le (Nat.cast_nonneg N), ← hadj, hcell']
    rw [hsum_int]
    exact setIntegral_mono_set habs'.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall Set.Ioc_subset_Ioi_self)
  have hdiv : ∀ m : ℕ, ((m : ℝ) / 2) ≤ ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / ((k : ℝ) + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ, mul_two, Finset.sum_range_add]
      have htail : (1 / 2 : ℝ) ≤
          ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / (((2 ^ m + k : ℕ) : ℝ) + 1) := by
        have hterm : ∀ k ∈ Finset.range (2 ^ m),
            (1 : ℝ) / (2 * (2 ^ m : ℝ)) ≤ (1 : ℝ) / (((2 ^ m + k : ℕ) : ℝ) + 1) := fun k hk ↦ by
          have hk_lt : k < 2 ^ m := Finset.mem_range.mp hk
          have hle : ((2 ^ m + k : ℕ) : ℝ) + 1 ≤ 2 * (2 ^ m : ℝ) := by
            push_cast
            have : (k : ℝ) + 1 ≤ (2 ^ m : ℝ) := by exact_mod_cast hk_lt
            linarith
          exact one_div_le_one_div_of_le (by positivity) hle
        calc (1 / 2 : ℝ) = ∑ _k ∈ Finset.range (2 ^ m), (1 : ℝ) / (2 * (2 ^ m : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              field_simp
              norm_cast
          _ ≤ ∑ k ∈ Finset.range (2 ^ m), (1 : ℝ) / (((2 ^ m + k : ℕ) : ℝ) + 1) :=
              Finset.sum_le_sum hterm
      push_cast at htail ⊢
      linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * ∫ t in Set.Ioi (0 : ℝ), ‖alternatingHarmonicStep t‖)
  linarith [hdiv m, hbound_harm (2 ^ m)]

/-- No distribution $T \in \mathcal{D}'(\mathbb{R}, \mathbb{C})$ decomposing into locally
integrable functions and Dirac derivatives $\delta^{(m)}(t - a)$ with $a \ge 0$ has
conditional Laplace transform whose forward differences fail to tend to zero at any
$z \in \mathcal{C}_L(T)$ and $h > 0$. -/
theorem not_remark_condConvSet_diverges :
    ¬ ∃ (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (f : ℂ → ℂ) (z : ℂ) (h : ℝ),
      IsLaplaceSingularDecomp (Set.Ici (0 : ℝ)) T ∧
        (∀ w ∈ laplaceDistCondConvSet T, f w = laplaceDistCondTransform T w) ∧
        z ∈ laplaceDistCondConvSet T ∧ 0 < h ∧
        ¬ Tendsto (fun n : ℕ ↦ forwardDiff h n f z) atTop (𝓝 0) := by
  rintro ⟨T, f, z, h, hT, hf, hz, hh, hnot⟩
  exact hnot (theorem1_forwardDiff_tendsto_zero_of_cond hT hf hz hh)

end Papers.arxiv_2404_04288

