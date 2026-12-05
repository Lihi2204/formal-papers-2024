module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Support
public import Papers.arxiv_2403_09584.Defs
public import Papers.arxiv_2403_09584.PotentialCalculus

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2403_09584.Examples2D
import Papers.arxiv_2403_09584.FourierSlices2D
import Papers.arxiv_2403_09584.NewtonianCalculus3D
import Papers.arxiv_2403_09584.PointPotentials3D

/-!
# Boundary-Singularity Counterexamples for Merely Continuous Newtonian Potential Densities

Logarithmic boundary-singularity counterexamples for Lemma 0.8 (`\label{example}`,
`main.tex:257–261`) and Lemma 0.15 (`\label{examples2}`, `main.tex:636–640`) of Tristram de Piro,
*Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`), proved under standard Lean
axioms.

When $\rho : \mathbb{R}^d \to \mathbb{R}$ ($d \in \{2, 3\}$) is continuous, nonnegative, nonzero,
and compactly supported, `newtonianPotential2D ρ` (resp. `newtonianPotential3D ρ`) is smooth
outside $W = \mathrm{tsupport}\,\rho$. Without the hypothesis $\mathrm{tsupport}\,\rho \subseteq
B(0, 1)$, if $\mathrm{tsupport}\,\rho$ meets the exterior region $\{\|p\| > 1\}$ with a
Dini-divergent modulus $(1 - \log(2 - q_0))^{-1}$:

* in 2D, $\partial_x f(2 + \varepsilon, 0) \to -\infty$ as $\varepsilon \to 0^+$, refuting
  `IsModerateDecrease2D (tsupport ρ)` for $\partial_x f$ and hence `IsQuasiNormal2D`;
* in 3D, on a narrow cone $\{|q_1|, |q_2| < (2 - q_0)/2\}$, $\partial_x^2 f(2 + \varepsilon, 0, 0)
  \to +\infty$ as $\varepsilon \to 0^+$, refuting `IsModerateDecreaseN3D 3 (tsupport ρ)` for
  `partialDeriv3 2 0 0 f` and hence `IsQuasiNormal3D`.

## Main declarations

* `Papers.«arxiv-2403.09584».equivProdEuclid2`,
  `Papers.«arxiv-2403.09584».measurePreserving_equivProdEuclid2`,
  `Papers.«arxiv-2403.09584».equivProdEuclid3`,
  `Papers.«arxiv-2403.09584».measurePreserving_equivProdEuclid3`: volume-preserving measurable
  equivalences for $\mathbb{R}^2$ and $\mathbb{R}^3$.
* `Papers.«arxiv-2403.09584».not_isQuasiNormal2D_newtonianPotential2D_of_continuous`:
  counterexample for Lemma 0.8, part 2 (`\label{example}`).
* `Papers.«arxiv-2403.09584».not_isQuasiNormal3D_newtonianPotential3D_of_continuous`:
  counterexample for Lemma 0.15, part 2 (`\label{examples2}`).

## Source correspondence

* `\label{example}` (formalization note): `not_isQuasiNormal2D_newtonianPotential2D_of_continuous`.
* `\label{examples2}` (formalization note):
  `not_isQuasiNormal3D_newtonianPotential3D_of_continuous`.

## Formalization notes

Documents the boundary-singularity counterexamples for Lemma 0.8 (`\label{example}`,
`main.tex:257–261`) and Lemma 0.15 (`\label{examples2}`, `main.tex:636–640`); the corresponding
theorems under `tsupport ρ ⊆ Metric.ball 0 1` (`newtonianPotential2D_isQuasiNormal2D` and
`newtonianPotential3D_isQuasiNormal3D`) are proved in `Examples2D.lean` and `Examples3D.lean` (see
`README.md#formalization-notes`).
-/

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

public section

namespace Papers.arxiv_2403_09584

private noncomputable def phiAux (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else max 0 (1 - 2 * t) * (1 - Real.log t)⁻¹

private lemma phiAux_nonneg (t : ℝ) : 0 ≤ phiAux t := by
  dsimp [phiAux]
  split_ifs with ht
  · exact le_rfl
  · by_cases hhalf : 1 - 2 * t ≤ 0
    · rw [max_eq_left hhalf, zero_mul]
    · push Not at hhalf
      have hlog : Real.log t < 0 := Real.log_neg (lt_of_not_ge ht) (by linarith)
      exact mul_nonneg (le_max_left _ _) (inv_nonneg.mpr (by linarith))

private lemma continuous_phiAux : Continuous phiAux := by
  rw [continuous_iff_continuousAt]; intro t₀
  rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
  · exact continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht₀) fun t ht ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt ht) h).symm)
  · rw [Metric.continuousAt_iff]; intro δ hδ
    let r : ℝ := min (1 / 2) (Real.exp (-δ⁻¹))
    refine ⟨r, lt_min (by norm_num) (Real.exp_pos _), fun {t} ht ↦ ?_⟩
    have htr : |t| < r := by simpa [Real.dist_eq] using ht
    rw [show phiAux 0 = 0 by simp [phiAux], Real.dist_eq, sub_zero, abs_of_nonneg (phiAux_nonneg t)]
    by_cases ht0 : t ≤ 0
    · simpa [phiAux, ht0] using hδ
    · push Not at ht0
      have ht_half : t < 1 / 2 := (lt_of_le_of_lt (le_abs_self t) htr).trans_le (min_le_left _ _)
      have ht_exp : t < Real.exp (-δ⁻¹) :=
        (lt_of_le_of_lt (le_abs_self t) htr).trans_le (min_le_right _ _)
      have hden : δ⁻¹ < 1 - Real.log t := by linarith [(Real.log_lt_iff_lt_exp ht0).mpr ht_exp]
      have hinv : (1 - Real.log t)⁻¹ < δ := by
        simpa [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hδ) hden
      have hphi : phiAux t ≤ (1 - Real.log t)⁻¹ := by
        dsimp [phiAux]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht0)]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (by linarith [inv_pos.mpr hδ]))
          (max_le zero_le_one (by linarith))
      exact hphi.trans_lt hinv
  · by_cases ht1 : t₀ < 1
    · have hcont : ContinuousOn (fun t : ℝ ↦ max 0 (1 - 2 * t) * (1 - Real.log t)⁻¹) (Ioo 0 1) :=
        ((by fun_prop : Continuous fun t : ℝ ↦ max 0 (1 - 2 * t)).continuousOn).mul
          ((continuousOn_const.sub (Real.continuousOn_log.mono fun x (hx : x ∈ Ioo 0 1) ↦
            hx.1.ne')).inv₀ fun x (hx : x ∈ Ioo 0 1) ↦
            show 1 - Real.log x ≠ 0 by linarith [Real.log_neg hx.1 hx.2])
      exact (hcont.continuousAt (isOpen_Ioo.mem_nhds ⟨ht₀, ht1⟩)).congr
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨ht₀, ht1⟩) fun t ht ↦
          (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht.1)).symm)
    · have ht_half : 1 / 2 < t₀ := by linarith
      exact continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht_half)
        fun t (ht : 1 / 2 < t) ↦ by
          dsimp [phiAux]; split_ifs with h0
          · rfl
          · rw [max_eq_left (by linarith), zero_mul])

private noncomputable def counterexDensity (q : Euclid2) : ℝ :=
  phiAux (2 - q 0) * max 0 (1 - 2 * |q 1|)

/-- Canonical volume-preserving measurable equivalence $\mathbb{R} \times \mathbb{R} \simeq
\mathbb{R}^2$. -/
noncomputable def equivProdEuclid2 : ℝ × ℝ ≃ᵐ Euclid2 :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

/-- Evaluation of `equivProdEuclid2` on `(x, y)`. -/
@[simp]
lemma equivProdEuclid2_apply (xy : ℝ × ℝ) : equivProdEuclid2 xy = vec2 xy.1 xy.2 := by
  ext i; fin_cases i <;> rfl

/-- `equivProdEuclid2` preserves Lebesgue measure. -/
lemma measurePreserving_equivProdEuclid2 :
    MeasurePreserving equivProdEuclid2 volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

/-- Counterexample for Lemma 0.8 (`\label{example}`), part 2: without the hypothesis
`tsupport ρ ⊆ Metric.ball 0 1`, there exists a continuous, nonnegative, compactly supported,
nonzero density $\rho : \mathbb{R}^2 \to \mathbb{R}$ for which `newtonianPotential2D ρ` fails
`IsModerateDecrease2D (tsupport ρ) (fun p ↦ fderiv ℝ (newtonianPotential2D ρ) p e20)` and hence
fails `IsQuasiNormal2D (tsupport ρ) (newtonianPotential2D ρ)`. -/
theorem not_isQuasiNormal2D_newtonianPotential2D_of_continuous :
    ∃ ρ : Euclid2 → ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧ (∀ q, 0 ≤ ρ q) ∧ ρ ≠ 0 ∧
      ¬ IsModerateDecrease2D (tsupport ρ) (fun p ↦ fderiv ℝ (newtonianPotential2D ρ) p e20) ∧
      ¬ IsQuasiNormal2D (tsupport ρ) (newtonianPotential2D ρ) := by
  have hcont : Continuous counterexDensity :=
    (continuous_phiAux.comp (continuous_const.sub (PiLp.continuous_apply 2 _ 0))).mul
      (by fun_prop)
  have hnn : ∀ q, 0 ≤ counterexDensity q := fun q ↦
    mul_nonneg (phiAux_nonneg _) (le_max_left _ _)
  have hsupp_sub : Function.support counterexDensity ⊆
      Metric.closedBall (0 : Euclid2) 3 ∩ {q : Euclid2 | q 0 ≤ 2} := fun q hq ↦ by
    have h1 : phiAux (2 - q 0) ≠ 0 := fun h0 ↦ hq (by simp [counterexDensity, h0])
    have h2 : max 0 (1 - 2 * |q 1|) ≠ 0 := fun h0 ↦ hq (by simp [counterexDensity, h0])
    have hq0_pos : 0 < 2 - q 0 := by
      by_contra hle
      have hle' : 2 - q 0 ≤ 0 := not_lt.mp hle
      exact h1 (by simp [phiAux, hle'])
    have hq0_half : 2 - q 0 < 1 / 2 := by
      by_contra hle; push Not at hle
      exact h1 (by
        dsimp [phiAux]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq0_pos),
          max_eq_left (by linarith), zero_mul])
    have hq1_half : |q 1| < 1 / 2 := by
      by_contra hle; push Not at hle; exact h2 (max_eq_left (by linarith))
    have hnorm_sq : ‖q‖ ^ 2 ≤ 3 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      have hq0_sq : (q 0) ^ 2 ≤ 4 := by
        have h32 : (3 / 2 : ℝ) < q 0 := by linarith
        have h20 : q 0 < 2 := by linarith
        nlinarith
      have hq1_sq : (q 1) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs (q 1)]
        nlinarith [abs_nonneg (q 1)]
      nlinarith
    refine ⟨?_, show q 0 ≤ 2 by linarith⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm_sq
  have htsupp_sub : tsupport counterexDensity ⊆
      Metric.closedBall (0 : Euclid2) 3 ∩ {q : Euclid2 | q 0 ≤ 2} :=
    closure_minimal hsupp_sub (Metric.isClosed_closedBall.inter
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const))
  have hsupp : HasCompactSupport counterexDensity :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 3)
      fun q hq ↦ (hsupp_sub hq).1
  have hne : counterexDensity ≠ 0 := fun h ↦ by
    have hval := congr_fun h (vec2 (7 / 4) 0)
    simp only [Pi.zero_apply] at hval
    have hlog : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hphi : 0 < phiAux (2 - (7 / 4 : ℝ)) := by
      dsimp [phiAux]
      rw [ite_eq_right_iff.mpr (by norm_num), show (2 - 7 / 4 : ℝ) = 1 / 4 by norm_num,
        max_eq_right (by norm_num)]
      exact mul_pos (by norm_num) (inv_pos.mpr (by linarith))
    have hcd : 0 < counterexDensity (vec2 (7 / 4) 0) := by
      change 0 < phiAux (2 - (7 / 4 : ℝ)) * max 0 (1 - 2 * |(0 : ℝ)|)
      simp only [abs_zero, mul_zero, sub_zero, max_eq_right zero_le_one, mul_one]
      exact hphi
    linarith
  have hnot_mod : ¬ IsModerateDecrease2D (tsupport counterexDensity)
      (fun p ↦ fderiv ℝ (newtonianPotential2D counterexDensity) p e20) := by
    rintro ⟨C, hC, hbound⟩
    let M : ℝ := 36 * C + Real.log (1 - Real.log (1 / 8)) + 1
    let ε : ℝ := min (1 / 32) (Real.exp (-Real.exp (max M 0)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
    have hε_lt : ε < 1 / 16 := (min_le_left _ _).trans_lt (by norm_num)
    have hlog_big : M < Real.log (1 - Real.log ε) := by
      have h1 : Real.log ε ≤ -Real.exp (max M 0) :=
        (Real.log_le_log hε_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
      have h2 : Real.exp M < 1 - Real.log ε :=
        (Real.exp_le_exp.mpr (le_max_left M 0)).trans_lt (by linarith)
      exact (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos M])).mpr h2
    let p : Euclid2 := vec2 (2 + ε) 0
    have hp_compl : p ∈ (tsupport counterexDensity)ᶜ := fun hpK ↦ by
      have hq2 : p 0 ≤ 2 := (htsupp_sub hpK).2
      change 2 + ε ≤ 2 at hq2; linarith
    have hp_norm : ‖p‖ = 2 + ε := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
      dsimp [p]; rw [norm_vec2_sq]; ring
    have hp1 : 1 < ‖p‖ := by linarith
    have hle := hbound p hp_compl hp1
    have hC_bound : C / ‖p‖ ^ 2 < C := by
      have h1sq : 1 < ‖p‖ ^ 2 := one_lt_pow₀ hp1 two_ne_zero
      rw [div_lt_iff₀ (zero_lt_one.trans h1sq)]; exact lt_mul_of_one_lt_right hC h1sq
    let G : Euclid2 → ℝ := fun q ↦
      counterexDensity q * (2 + ε - q 0) * ((2 + ε - q 0) ^ 2 + q 1 ^ 2) ^ (-(3 / 2 : ℝ))
    have hG_nn : ∀ q : Euclid2, 0 ≤ G q := fun q ↦ by
      by_cases hq2 : q 0 ≤ 2
      · exact mul_nonneg (mul_nonneg (hnn q) (by linarith)) (Real.rpow_nonneg (by positivity) _)
      · push Not at hq2
        have h0 : counterexDensity q = 0 := by
          dsimp [counterexDensity, phiAux]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 2 - q 0 ≤ 0) h, zero_mul]
        simp [G, h0]
    have hG_int : Integrable G := by
      have hG_cont : ContinuousOn G (tsupport counterexDensity) :=
        ((hcont.continuousOn.mul
          (by fun_prop : Continuous fun q : Euclid2 ↦ 2 + ε - q 0).continuousOn).mul
          ((by fun_prop : Continuous fun q : Euclid2 ↦
              (2 + ε - q 0) ^ 2 + q 1 ^ 2).continuousOn.rpow_const
            fun q hq ↦ Or.inl (add_pos_of_pos_of_nonneg
              (sq_pos_of_pos (by
                have hq0_le : q 0 ≤ 2 := (htsupp_sub hq).2
                linarith)) (sq_nonneg _)).ne')).congr
          fun _ _ ↦ rfl
      refine (integrableOn_iff_integrable_of_support_subset
        (f := G) (s := tsupport counterexDensity)
        fun q hq ↦ subset_tsupport _ fun h0 ↦ hq (by simp [G, h0])).mp
        (hG_cont.integrableOn_compact hsupp)
    have hfd_eq :
        fderiv ℝ (newtonianPotential2D counterexDensity) p e20 = -∫ q : Euclid2, G q := by
      rw [fderiv_newtonianPotential2D_apply hcont hsupp hp_compl e20]
      have hin : ∀ q : Euclid2, inner ℝ (p - q) e20 = 2 + ε - q 0 := fun q ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [p, e20_def]
      have hsq : ∀ q : Euclid2, ‖p - q‖ ^ 2 = (2 + ε - q 0) ^ 2 + q 1 ^ 2 := fun q ↦ by
        have := norm_vec2_sub_sq (2 + ε) 0 q 0; simpa [p] using this
      rw [← integral_neg]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ ?_).trans
        (integral_congr_ae (ae_of_all _ fun q ↦ ?_))
      · simp [image_eq_zero_of_notMem_tsupport hq]
      · dsimp only; rw [hin q, hsq q]; dsimp [G]; ring
    have hprod_eq : ∫ q : Euclid2, G q = ∫ xy : ℝ × ℝ, G (vec2 xy.1 xy.2) := by
      rw [← measurePreserving_equivProdEuclid2.integral_comp
        equivProdEuclid2.measurableEmbedding G]
      exact integral_congr_ae (ae_of_all _ fun xy ↦ by simp only [equivProdEuclid2_apply])
    let Ix : Set ℝ := Icc (2 - 1 / 8) (2 - ε)
    let Iy : Set ℝ := Icc (-(1 / 4)) (1 / 4)
    have hIx_le : 2 - 1 / 8 ≤ 2 - ε := by linarith
    have hGp_int_full : Integrable (fun xy : ℝ × ℝ ↦ G (vec2 xy.1 xy.2)) := by
      have h := (measurePreserving_equivProdEuclid2.integrable_comp_emb
        equivProdEuclid2.measurableEmbedding).mpr hG_int
      exact h.congr (ae_of_all _ fun xy ↦ by simp [Function.comp_apply, equivProdEuclid2_apply])
    have hGp_int_rect : IntegrableOn (fun xy : ℝ × ℝ ↦ G (vec2 xy.1 xy.2)) (Ix ×ˢ Iy) :=
      hGp_int_full.integrableOn
    have hGp_int_left : IntegrableOn (fun x ↦ ∫ y in Iy, G (vec2 x y)) Ix := by
      have h := hGp_int_rect
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
      exact h.integral_prod_left
    have hlow_rect : ∫ xy in Ix ×ˢ Iy, G (vec2 xy.1 xy.2) ≤ ∫ xy : ℝ × ℝ, G (vec2 xy.1 xy.2) :=
      setIntegral_le_integral hGp_int_full (ae_of_all _ fun xy ↦ hG_nn _)
    have hFubini : ∫ xy in Ix ×ˢ Iy, G (vec2 xy.1 xy.2) =
        ∫ x in Ix, ∫ y in Iy, G (vec2 x y) := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hGp_int_rect)
    let g_lb : ℝ → ℝ := fun x ↦ (1 / 36 : ℝ) * ((2 - x) * (1 - Real.log (2 - x)))⁻¹
    have hg_cont : ContinuousOn g_lb Ix := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ ?_ fun x hx ↦ ?_)
      · exact (continuous_const.sub continuous_id).continuousOn.mul
          (continuousOn_const.sub (Real.continuousOn_log.comp
            (continuous_const.sub continuous_id).continuousOn
            fun x (hx : x ∈ Ix) ↦ by
              have hx2 : x ≤ 2 - ε := hx.2
              have htx : 0 < 2 - x := by linarith
              exact htx.ne'))
      · have htx : 0 < 2 - x := by linarith [hx.2]
        exact mul_ne_zero htx.ne' (by linarith [Real.log_neg htx (by linarith [hx.1])])
    have hpt_x : ∀ x ∈ Ix, g_lb x ≤ ∫ y in Iy, G (vec2 x y) := fun x hx ↦ by
      let t : ℝ := 2 - x
      have ht_ge : ε ≤ t := by dsimp [t]; linarith [hx.2]
      have ht_le : t ≤ 1 / 8 := by dsimp [t]; linarith [hx.1]
      have ht_pos : 0 < t := hε_pos.trans_le ht_ge
      have hden_pos : 0 < 1 - Real.log t :=
        by linarith [Real.log_neg ht_pos (by linarith : t < 1)]
      let c_x : ℝ := (1 / 72 : ℝ) * (t ^ (-2 : ℝ) * (1 - Real.log t)⁻¹)
      have hsub_y : Icc (-t) t ⊆ Iy := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hGy_int : IntegrableOn (fun y : ℝ ↦ G (vec2 x y)) Iy := by
        refine ContinuousOn.integrableOn_Icc ?_
        have h1 : ContinuousOn (fun y : ℝ ↦ counterexDensity (vec2 x y)) Iy :=
          (hcont.comp (contDiff_vec2_right x).continuous).continuousOn
        have h2 : ContinuousOn (fun y : ℝ ↦
            (2 + ε - x) * ((2 + ε - x) ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ))) Iy :=
          continuousOn_const.mul ((continuous_const.add (continuous_pow 2)).continuousOn.rpow_const
            fun y _ ↦ Or.inl (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith [hx.2]))
              (sq_nonneg _)).ne')
        exact (h1.mul h2).congr fun y _ ↦ by dsimp [G]; ring
      have hpt_y : ∀ y ∈ Icc (-t) t, c_x ≤ G (vec2 x y) := fun y hy ↦ by
        have hy_abs : |y| ≤ t := abs_le.mpr hy
        have hphi_ge : (3 / 4 : ℝ) * (1 - Real.log t)⁻¹ ≤ phiAux t := by
          dsimp [phiAux]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_pos), max_eq_right (by linarith)]
          gcongr; linarith
        have hcd_ge : (3 / 8 : ℝ) * (1 - Real.log t)⁻¹ ≤ counterexDensity (vec2 x y) := by
          change (3 / 8 : ℝ) * (1 - Real.log t)⁻¹ ≤ phiAux t * max 0 (1 - 2 * |y|)
          calc (3 / 8 : ℝ) * (1 - Real.log t)⁻¹
              = ((3 / 4 : ℝ) * (1 - Real.log t)⁻¹) * (1 / 2) := by ring
            _ ≤ phiAux t * max 0 (1 - 2 * |y|) :=
                mul_le_mul hphi_ge (le_max_of_le_right (by linarith)) (by positivity)
                  (phiAux_nonneg t)
        have hsq_le : (2 + ε - x) ^ 2 + y ^ 2 ≤ (3 * t) ^ 2 := by
          have hux : 2 + ε - x = t + ε := by dsimp [t]; ring
          have h1 : (t + ε) ^ 2 ≤ (2 * t) ^ 2 := by
            nlinarith [ht_ge, ht_pos]
          have h2 : y ^ 2 ≤ t ^ 2 := by
            rw [← sq_abs y]
            exact pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
          rw [hux]; nlinarith [ht_pos]
        have hrpow_ge : (27 : ℝ)⁻¹ * t ^ (-3 : ℝ) ≤
            ((2 + ε - x) ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) := by
          have hpos_den : 0 < (2 + ε - x) ^ 2 + y ^ 2 :=
            add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (sq_nonneg _)
          have h1 := Real.rpow_le_rpow_of_nonpos hpos_den hsq_le (by norm_num : -(3 / 2 : ℝ) ≤ 0)
          have h2 : ((3 * t) ^ 2) ^ (-(3 / 2 : ℝ)) = (27 : ℝ)⁻¹ * t ^ (-3 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num,
              Real.mul_rpow (by norm_num) ht_pos.le,
              show (3 : ℝ) ^ (-3 : ℝ) = (27 : ℝ)⁻¹ by norm_num]
          exact h2 ▸ h1
        have hnum_ge : t ≤ 2 + ε - x := by dsimp [t]; linarith
        change c_x ≤ counterexDensity (vec2 x y) * (2 + ε - x) *
          ((2 + ε - x) ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ))
        calc c_x = ((3 / 8 : ℝ) * (1 - Real.log t)⁻¹) * t * ((27 : ℝ)⁻¹ * t ^ (-3 : ℝ)) := by
              dsimp only [c_x]
              have htp2 : t ^ (-2 : ℝ) = t * t ^ (-3 : ℝ) := by
                calc t ^ (-2 : ℝ) = t ^ ((1 : ℝ) + (-3 : ℝ)) := by norm_num
                  _ = t ^ (1 : ℝ) * t ^ (-3 : ℝ) := Real.rpow_add ht_pos 1 (-3)
                  _ = t * t ^ (-3 : ℝ) := by rw [Real.rpow_one]
              rw [htp2]
              ring
          _ ≤ counterexDensity (vec2 x y) * (2 + ε - x) *
                ((2 + ε - x) ^ 2 + y ^ 2) ^ (-(3 / 2 : ℝ)) :=
              mul_le_mul (mul_le_mul hcd_ge hnum_ge ht_pos.le (hnn _)) hrpow_ge
                (by positivity) (mul_nonneg (hnn _) (by linarith))
      have h1 : ∫ _ in Icc (-t) t, c_x ≤ ∫ y in Icc (-t) t, G (vec2 x y) :=
        setIntegral_mono_on
          (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
          (hGy_int.mono_set hsub_y) measurableSet_Icc hpt_y
      have h2 : ∫ y in Icc (-t) t, G (vec2 x y) ≤ ∫ y in Iy, G (vec2 x y) :=
        setIntegral_mono_set hGy_int (ae_restrict_mem measurableSet_Icc |>.mono
          fun y _ ↦ hG_nn (vec2 x y)) (Eventually.of_forall fun y hy ↦ hsub_y hy)
      have hconst_val : ∫ _ in Icc (-t) t, c_x = g_lb x := by
        rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
        have htp : t * t ^ (-2 : ℝ) = t⁻¹ := by
          calc t * t ^ (-2 : ℝ) = t ^ (1 : ℝ) * t ^ (-2 : ℝ) := by rw [Real.rpow_one]
            _ = t ^ (-1 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num
            _ = t⁻¹ := Real.rpow_neg_one t
        dsimp [c_x, g_lb]
        calc (t - -t) * ((1 / 72 : ℝ) * (t ^ (-2 : ℝ) * (1 - Real.log t)⁻¹))
            = (1 / 36 : ℝ) * ((t * t ^ (-2 : ℝ)) * (1 - Real.log t)⁻¹) := by ring
          _ = (1 / 36 : ℝ) * (t * (1 - Real.log t))⁻¹ := by rw [htp, mul_inv]
      exact hconst_val ▸ (h1.trans h2)
    have hftc : ∫ x in Ix, g_lb x =
        (1 / 36 : ℝ) * (Real.log (1 - Real.log ε) - Real.log (1 - Real.log (1 / 8))) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hIx_le]
      let H : ℝ → ℝ := fun x ↦ (1 / 36 : ℝ) * Real.log (1 - Real.log (2 - x))
      have hH_deriv : ∀ x ∈ uIcc (2 - 1 / 8) (2 - ε), HasDerivAt H (g_lb x) x := fun x hx ↦ by
        rw [uIcc_of_le hIx_le] at hx
        have htx : 0 < 2 - x := by linarith [hx.2]
        have hden : 0 < 1 - Real.log (2 - x) :=
          by linarith [Real.log_neg htx (by linarith [hx.1])]
        have hd1 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) x := (hasDerivAt_id' x).const_sub 2
        have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.log (2 - s)) (-((2 - x)⁻¹ * -1)) x := by
          simpa [Function.comp_def] using ((Real.hasDerivAt_log htx.ne').comp x hd1).const_sub 1
        have hd3 := ((Real.hasDerivAt_log hden.ne').comp x hd2).const_mul (1 / 36 : ℝ)
        simpa [H, Function.comp_def, g_lb, mul_inv, mul_comm, mul_assoc, mul_left_comm] using hd3
      have hg_int : IntervalIntegrable g_lb volume (2 - 1 / 8) (2 - ε) :=
        (hg_cont.mono (by rw [uIcc_of_le hIx_le])).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hg_int]
      dsimp [H]; rw [show 2 - (2 - ε) = ε by ring, show 2 - (2 - 1 / 8 : ℝ) = 1 / 8 by ring]; ring
    have hx_mono : ∫ x in Ix, g_lb x ≤ ∫ x in Ix, ∫ y in Iy, G (vec2 x y) :=
      setIntegral_mono_on hg_cont.integrableOn_Icc hGp_int_left measurableSet_Icc hpt_x
    have hint_ge : C + 1 / 36 ≤ ∫ q : Euclid2, G q := by
      have h1 : C + 1 / 36 < (1 / 36 : ℝ) *
          (Real.log (1 - Real.log ε) - Real.log (1 - Real.log (1 / 8))) := by
        dsimp [M] at hlog_big; linarith
      linarith [h1, hftc, hx_mono, hFubini, hlow_rect, hprod_eq]
    have hfd_abs : C + 1 / 36 ≤ |fderiv ℝ (newtonianPotential2D counterexDensity) p e20| := by
      rw [hfd_eq, abs_neg, abs_of_nonneg (integral_nonneg hG_nn)]; exact hint_ge
    linarith
  exact ⟨counterexDensity, hcont, hsupp, hnn, hne, hnot_mod, fun hq ↦ hnot_mod hq.2.2.2.2.2.2.1⟩

/-- Canonical volume-preserving measurable equivalence $\mathbb{R} \times (\mathbb{R} \times
\mathbb{R}) \simeq \mathbb{R}^3$. -/
noncomputable def equivProdEuclid3 : ℝ × (ℝ × ℝ) ≃ᵐ Euclid3 :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

/-- Evaluation of `equivProdEuclid3` on `(x, (y, z))`. -/
@[simp]
lemma equivProdEuclid3_apply (xyz : ℝ × (ℝ × ℝ)) :
    equivProdEuclid3 xyz = vec3 xyz.1 xyz.2.1 xyz.2.2 := by
  ext i; fin_cases i <;> rfl

/-- `equivProdEuclid3` preserves Lebesgue measure. -/
lemma measurePreserving_equivProdEuclid3 :
    MeasurePreserving equivProdEuclid3 volume volume :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).comp
    ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ).symm)

private noncomputable def counterexDensity3D (q : Euclid3) : ℝ :=
  if 2 - q 0 ≤ 0 then 0
  else phiAux (2 - q 0) * max 0 (1 - 2 * |q 1| / (2 - q 0)) * max 0 (1 - 2 * |q 2| / (2 - q 0))

private lemma counterexDensity3D_bounds (q : Euclid3) :
    0 ≤ counterexDensity3D q ∧ counterexDensity3D q ≤ phiAux (2 - q 0) := by
  dsimp [counterexDensity3D]
  split_ifs with ht
  · exact ⟨le_rfl, phiAux_nonneg _⟩
  · push Not at ht
    have hm1 : max 0 (1 - 2 * |q 1| / (2 - q 0)) ≤ 1 :=
      max_le zero_le_one (sub_le_self 1 (by positivity))
    have hm2 : max 0 (1 - 2 * |q 2| / (2 - q 0)) ≤ 1 :=
      max_le zero_le_one (sub_le_self 1 (by positivity))
    exact ⟨mul_nonneg (mul_nonneg (phiAux_nonneg _) (le_max_left _ _)) (le_max_left _ _),
      (mul_le_of_le_one_right (mul_nonneg (phiAux_nonneg _) (le_max_left _ _)) hm2).trans
        (mul_le_of_le_one_right (phiAux_nonneg _) hm1)⟩

private lemma counterexDensity3D_vec3_of_pos {x y z : ℝ} (hx : 0 < 2 - x) :
    counterexDensity3D (vec3 x y z) =
      phiAux (2 - x) * max 0 (1 - 2 * |y| / (2 - x)) *
        max 0 (1 - 2 * |z| / (2 - x)) := by
  rw [counterexDensity3D, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

private lemma continuous_counterexDensity3D : Continuous counterexDensity3D := by
  rw [continuous_iff_continuousAt]; intro q₀
  rcases lt_trichotomy (2 - q₀ 0) 0 with ht₀ | ht₀ | ht₀
  · have hu : IsOpen {q : Euclid3 | 2 - q 0 < 0} :=
      isOpen_lt (continuous_const.sub (PiLp.continuous_apply 2 _ 0)) continuous_const
    exact continuousAt_const.congr (Filter.eventually_of_mem (hu.mem_nhds ht₀) fun q hq ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hq) h).symm)
  · rw [Metric.continuousAt_iff]; intro δ hδ
    have hphi_cont : Continuous (fun q : Euclid3 ↦ phiAux (2 - q 0)) :=
      continuous_phiAux.comp (continuous_const.sub (PiLp.continuous_apply 2 _ 0))
    obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hphi_cont.continuousAt δ hδ
    refine ⟨r, hr, fun {q} hq ↦ ?_⟩
    have hq0_zero : counterexDensity3D q₀ = 0 := by simp [counterexDensity3D, ht₀.le]
    have hphi0 : phiAux (2 - q₀ 0) = 0 := by rw [ht₀]; simp [phiAux]
    have hb := hball hq
    rw [Real.dist_eq, hphi0, sub_zero, abs_of_nonneg (phiAux_nonneg _)] at hb
    rw [Real.dist_eq, hq0_zero, sub_zero, abs_of_nonneg (counterexDensity3D_bounds q).1]
    exact (counterexDensity3D_bounds q).2.trans_lt hb
  · have hu : IsOpen {q : Euclid3 | 0 < 2 - q 0} :=
      isOpen_lt continuous_const (continuous_const.sub (PiLp.continuous_apply 2 _ 0))
    have hc_on : ContinuousOn (fun q : Euclid3 ↦ phiAux (2 - q 0) *
        max 0 (1 - 2 * |q 1| / (2 - q 0)) * max 0 (1 - 2 * |q 2| / (2 - q 0)))
        {q : Euclid3 | 0 < 2 - q 0} := by
      have ht_c : Continuous (fun q : Euclid3 ↦ 2 - q 0) :=
        continuous_const.sub (PiLp.continuous_apply 2 _ 0)
      have hf1 : ContinuousOn (fun q : Euclid3 ↦ max 0 (1 - 2 * |q 1| / (2 - q 0)))
          {q : Euclid3 | 0 < 2 - q 0} :=
        (by fun_prop : Continuous fun x : ℝ ↦ max 0 x).comp_continuousOn
          (continuousOn_const.sub
            (((continuous_const.mul (PiLp.continuous_apply 2 _ 1).abs).continuousOn).div
              ht_c.continuousOn fun q (hq : 0 < 2 - q 0) ↦ hq.ne'))
      have hf2 : ContinuousOn (fun q : Euclid3 ↦ max 0 (1 - 2 * |q 2| / (2 - q 0)))
          {q : Euclid3 | 0 < 2 - q 0} :=
        (by fun_prop : Continuous fun x : ℝ ↦ max 0 x).comp_continuousOn
          (continuousOn_const.sub
            (((continuous_const.mul (PiLp.continuous_apply 2 _ 2).abs).continuousOn).div
              ht_c.continuousOn fun q (hq : 0 < 2 - q 0) ↦ hq.ne'))
      exact (((continuous_phiAux.comp ht_c).continuousOn).mul hf1).mul hf2
    exact (hc_on.continuousAt (hu.mem_nhds ht₀)).congr
      (Filter.eventually_of_mem (hu.mem_nhds ht₀) fun q (hq : 0 < 2 - q 0) ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hq)).symm)

private lemma partialDeriv3_200_pointPotential3D (q p : Euclid3) (hpq : p ≠ q) :
    partialDeriv3 2 0 0 (pointPotential3D q) p =
      (2 * (p 0 - q 0) ^ 2 - ((p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2)) *
        ((p 0 - q 0) ^ 2 + ((p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2)) ^ (-(5 / 2 : ℝ)) := by
  have hu : IsOpen (({q} : Set Euclid3)ᶜ) := isClosed_singleton.isOpen_compl
  have hsm_q : ContDiffOn ℝ ∞ (pointPotential3D q) ({q} : Set Euclid3)ᶜ :=
    (contDiffOn_inv_sqrt_norm3_sq_add (a := q) (d := 0) fun r hr ↦ by
      have hne : r - q ≠ 0 := sub_ne_zero.mpr (by simpa using hr)
      simpa using sq_pos_of_pos (norm_pos_iff.mpr hne)).congr fun r _ ↦ by
        rw [pointPotential3D_def, zero_pow two_ne_zero, add_zero, ← Real.rpow_natCast,
          ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
          Real.rpow_neg_one]
  let g1 : Euclid3 → ℝ := fun r ↦ fderiv ℝ (pointPotential3D q) r e30
  have hg1_sm : ContDiffOn ℝ ∞ g1 ({q} : Set Euclid3)ᶜ :=
    (hsm_q.fderiv_of_isOpen hu (m := ∞) (by simp)).clm_apply contDiffOn_const
  let line : ℝ → Euclid3 := fun t ↦ vec3 t (p 1) (p 2)
  have hline_sm : ContDiff ℝ ∞ line := by
    have h : line = fun t ↦ t • e30 + (p 1 • e31 + p 2 • e32) := funext fun t ↦ by
      ext i; fin_cases i <;> simp [line, vec3_def, e30_def, e31_def, e32_def]
    rw [h]; exact (contDiff_id.smul contDiff_const).add contDiff_const
  have hline_d : ∀ t : ℝ, HasDerivAt line e30 t := fun t ↦ by
    have h : line = fun s ↦ s • e30 + (p 1 • e31 + p 2 • e32) := funext fun s ↦ by
      ext i; fin_cases i <;> simp [line, vec3_def, e30_def, e31_def, e32_def]
    rw [h]
    have hd := ((hasDerivAt_id t).smul_const e30).add_const (p 1 • e31 + p 2 • e32)
    rwa [one_smul] at hd
  have hu1 : IsOpen {t : ℝ | line t ≠ q} := hu.preimage hline_sm.continuous
  have hp0 : p 0 ∈ {t : ℝ | line t ≠ q} := by simpa [line, vec3_eta] using hpq
  have hev1 : deriv (pointPotential3D q ∘ line) =ᶠ[𝓝 (p 0)] (g1 ∘ line) :=
    Filter.eventually_of_mem (hu1.mem_nhds hp0) fun t ht ↦
      (((hsm_q.differentiableOn (by simp)).differentiableAt
        (hu.mem_nhds ht)).hasFDerivAt.comp_hasDerivAt t (hline_d t)).deriv
  have hd2 : deriv (g1 ∘ line) (p 0) = fderiv ℝ g1 p e30 := by
    have h1 := (((hg1_sm.differentiableOn (by simp)).differentiableAt
      (hu.mem_nhds hp0)).hasFDerivAt.comp_hasDerivAt (p 0) (hline_d (p 0))).deriv
    simpa [line, vec3_eta] using h1
  have hiter : partialDeriv3 2 0 0 (pointPotential3D q) p =
      iteratedDeriv 2 (pointPotential3D q ∘ line) (p 0) := by
    rw [iteratedDeriv_succ', iteratedDeriv_one, hev1.deriv_eq, hd2]
    simp [g1]
  have hquad_eq : pointPotential3D q ∘ line =
      invSqrtQuad1D (q 0) ((p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := funext fun t ↦ by
    dsimp [Function.comp_apply, line, invSqrtQuad1D_def]
    rw [pointPotential3D_def]
    have hsq : ‖vec3 t (p 1) (p 2) - q‖ ^ 2 =
        (t - q 0) ^ 2 + ((p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
      have := norm_vec3_sub_sq t (p 1) (p 2) q 0; linarith
    rw [← hsq, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
      show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hpos : 0 < (p 0 - q 0) ^ 2 + ((p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2) := by
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hpq))
    have h1 := norm_vec3_sub_sq (p 0) (p 1) (p 2) q 0
    rw [vec3_eta] at h1; linarith
  rw [hiter, hquad_eq, (iteratedDeriv_invSqrtQuad1D hpos).2.1]

private lemma counterex3D_slice_lower_bound {ε x : ℝ} (hε_pos : 0 < ε)
    (hG_nn : ∀ yz : ℝ × ℝ, 0 ≤ counterexDensity3D (vec3 x yz.1 yz.2) *
      ((2 * (2 + ε - x) ^ 2 - (yz.1 ^ 2 + yz.2 ^ 2)) *
        ((2 + ε - x) ^ 2 + (yz.1 ^ 2 + yz.2 ^ 2)) ^ (-(5 / 2 : ℝ))))
    (hx : x ∈ Icc (2 - 1 / 8) (2 - ε)) :
    (1 / 5184 : ℝ) * ((2 - x) * (1 - Real.log (2 - x)))⁻¹ ≤
      ∫ yz in Icc (-(1 / 4) : ℝ) (1 / 4) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4),
        counterexDensity3D (vec3 x yz.1 yz.2) *
          ((2 * (2 + ε - x) ^ 2 - (yz.1 ^ 2 + yz.2 ^ 2)) *
            ((2 + ε - x) ^ 2 + (yz.1 ^ 2 + yz.2 ^ 2)) ^ (-(5 / 2 : ℝ))) := by
  obtain ⟨t, ht_eq⟩ : ∃ t : ℝ, t = 2 - x := ⟨2 - x, rfl⟩
  have ht_ge : ε ≤ t := by linarith [hx.2, ht_eq]
  have ht_le : t ≤ 1 / 8 := by linarith [hx.1, ht_eq]
  have ht_pos : 0 < t := hε_pos.trans_le ht_ge
  have htx_pos : 0 < 2 - x := ht_eq ▸ ht_pos
  let Iyz : Set (ℝ × ℝ) := Icc (-(1 / 4)) (1 / 4) ×ˢ Icc (-(1 / 4)) (1 / 4)
  let c_x : ℝ := (1 / 1296 : ℝ) * (t ^ (-3 : ℝ) * (1 - Real.log t)⁻¹)
  let Jt : Set (ℝ × ℝ) := Icc (-(t / 4)) (t / 4) ×ˢ Icc (-(t / 4)) (t / 4)
  have hJt_meas : MeasurableSet Jt := measurableSet_Icc.prod measurableSet_Icc
  have hsub_yz : Jt ⊆ Iyz := Set.prod_mono
    (fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩)
  let F : ℝ × ℝ → ℝ := fun yz ↦ counterexDensity3D (vec3 x yz.1 yz.2) *
    ((2 * (2 + ε - x) ^ 2 - (yz.1 ^ 2 + yz.2 ^ 2)) *
      ((2 + ε - x) ^ 2 + (yz.1 ^ 2 + yz.2 ^ 2)) ^ (-(5 / 2 : ℝ)))
  have hGyz_int : IntegrableOn F Iyz := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    have hvec_c : Continuous (fun yz : ℝ × ℝ ↦ vec3 x yz.1 yz.2) := by
      have h : (fun yz : ℝ × ℝ ↦ vec3 x yz.1 yz.2) =
          fun yz ↦ x • e30 + yz.1 • e31 + yz.2 • e32 :=
        funext fun yz ↦ by ext i; fin_cases i <;> simp [vec3_def, e30_def, e31_def, e32_def]
      rw [h]; exact (continuous_const.add (continuous_fst.smul continuous_const)).add
        (continuous_snd.smul continuous_const)
    have h1 : ContinuousOn (fun yz : ℝ × ℝ ↦ counterexDensity3D (vec3 x yz.1 yz.2)) Iyz :=
      (continuous_counterexDensity3D.comp hvec_c).continuousOn
    have h2 : ContinuousOn (fun yz : ℝ × ℝ ↦
        (2 * (2 + ε - x) ^ 2 - (yz.1 ^ 2 + yz.2 ^ 2)) *
          ((2 + ε - x) ^ 2 + (yz.1 ^ 2 + yz.2 ^ 2)) ^ (-(5 / 2 : ℝ))) Iyz :=
      (by fun_prop : Continuous fun yz : ℝ × ℝ ↦
          2 * (2 + ε - x) ^ 2 - (yz.1 ^ 2 + yz.2 ^ 2)).continuousOn.mul
        ((by fun_prop : Continuous fun yz : ℝ × ℝ ↦
            (2 + ε - x) ^ 2 + (yz.1 ^ 2 + yz.2 ^ 2)).continuousOn.rpow_const
          fun yz _ ↦ Or.inl (add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith [hx.2]))
            (by positivity)).ne')
    exact h1.mul h2
  have hpt_yz : ∀ yz ∈ Jt, c_x ≤ F yz := fun yz hyz ↦ by
    have hy_abs : |yz.1| ≤ t / 4 := abs_le.mpr hyz.1
    have hz_abs : |yz.2| ≤ t / 4 := abs_le.mpr hyz.2
    have hden_pos : 0 < 1 - Real.log t :=
      by linarith [Real.log_neg ht_pos (by linarith : t < 1)]
    have hphi_ge : (3 / 4 : ℝ) * (1 - Real.log t)⁻¹ ≤ phiAux t := by
      dsimp [phiAux]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht_pos), max_eq_right (by linarith)]
      exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hden_pos.le)
    have hm1_ge : (1 / 2 : ℝ) ≤ max 0 (1 - 2 * |yz.1| / t) := by
      refine le_max_of_le_right ?_
      have : 2 * |yz.1| / t ≤ 1 / 2 := (div_le_iff₀ ht_pos).mpr (by linarith)
      linarith
    have hm2_ge : (1 / 2 : ℝ) ≤ max 0 (1 - 2 * |yz.2| / t) := by
      refine le_max_of_le_right ?_
      have : 2 * |yz.2| / t ≤ 1 / 2 := (div_le_iff₀ ht_pos).mpr (by linarith)
      linarith
    have hcd_ge : (3 / 16 : ℝ) * (1 - Real.log t)⁻¹ ≤
        counterexDensity3D (vec3 x yz.1 yz.2) := by
      rw [counterexDensity3D_vec3_of_pos htx_pos, ← ht_eq]
      calc (3 / 16 : ℝ) * (1 - Real.log t)⁻¹
          = (3 / 4 : ℝ) * (1 - Real.log t)⁻¹ * (1 / 2) * (1 / 2) := by ring
        _ ≤ phiAux t * max 0 (1 - 2 * |yz.1| / t) * max 0 (1 - 2 * |yz.2| / t) :=
            mul_le_mul (mul_le_mul hphi_ge hm1_ge (by norm_num) (phiAux_nonneg t))
              hm2_ge (by norm_num) (mul_nonneg (phiAux_nonneg t) (le_max_left _ _))
    have hux : 2 + ε - x = t + ε := by linarith [ht_eq]
    have hy_sq : yz.1 ^ 2 ≤ t ^ 2 / 16 := by
      rw [← sq_abs yz.1]; nlinarith [abs_nonneg yz.1, ht_pos]
    have hz_sq : yz.2 ^ 2 ≤ t ^ 2 / 16 := by
      rw [← sq_abs yz.2]; nlinarith [abs_nonneg yz.2, ht_pos]
    have hnum_ge : t ^ 2 ≤ 2 * (2 + ε - x) ^ 2 - (yz.1 ^ 2 + yz.2 ^ 2) := by
      rw [hux]; nlinarith [ht_pos, hε_pos]
    have hsq_le : (2 + ε - x) ^ 2 + (yz.1 ^ 2 + yz.2 ^ 2) ≤ (3 * t) ^ 2 := by
      have h1 : (t + ε) ^ 2 ≤ (2 * t) ^ 2 := by nlinarith [ht_ge, ht_pos]
      rw [hux]; nlinarith [ht_pos]
    have hrpow_ge : (243 : ℝ)⁻¹ * t ^ (-5 : ℝ) ≤
        ((2 + ε - x) ^ 2 + (yz.1 ^ 2 + yz.2 ^ 2)) ^ (-(5 / 2 : ℝ)) := by
      have hpos_den : 0 < (2 + ε - x) ^ 2 + (yz.1 ^ 2 + yz.2 ^ 2) :=
        add_pos_of_pos_of_nonneg (sq_pos_of_pos (by linarith)) (by positivity)
      have h1 := Real.rpow_le_rpow_of_nonpos hpos_den hsq_le (by norm_num : -(5 / 2 : ℝ) ≤ 0)
      have h2 : ((3 * t) ^ 2) ^ (-(5 / 2 : ℝ)) = (243 : ℝ)⁻¹ * t ^ (-5 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * -(5 / 2 : ℝ) = -5 by norm_num,
          Real.mul_rpow (by norm_num) ht_pos.le,
          show (3 : ℝ) ^ (-5 : ℝ) = (243 : ℝ)⁻¹ by norm_num]
      exact h2 ▸ h1
    dsimp only [F]
    calc c_x = ((3 / 16 : ℝ) * (1 - Real.log t)⁻¹) *
          (t ^ 2 * ((243 : ℝ)⁻¹ * t ^ (-5 : ℝ))) := by
          dsimp only [c_x]
          rw [show t ^ (-3 : ℝ) = t ^ 2 * t ^ (-5 : ℝ) by
            rw [← Real.rpow_natCast, ← Real.rpow_add ht_pos]; norm_num]
          ring
      _ ≤ counterexDensity3D (vec3 x yz.1 yz.2) *
            ((2 * (2 + ε - x) ^ 2 - (yz.1 ^ 2 + yz.2 ^ 2)) *
              ((2 + ε - x) ^ 2 + (yz.1 ^ 2 + yz.2 ^ 2)) ^ (-(5 / 2 : ℝ))) :=
          mul_le_mul hcd_ge (mul_le_mul hnum_ge hrpow_ge (by positivity) (by nlinarith))
            (by positivity) (counterexDensity3D_bounds _).1
  have hJt_fin : volume Jt ≠ ⊤ :=
    (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have h1 : ∫ _ in Jt, c_x ≤ ∫ yz in Jt, F yz :=
    setIntegral_mono_on (integrableOn_const hJt_fin) (hGyz_int.mono_set hsub_yz) hJt_meas hpt_yz
  have h2 : ∫ yz in Jt, F yz ≤ ∫ yz in Iyz, F yz :=
    setIntegral_mono_set hGyz_int (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)
      |>.mono fun yz _ ↦ hG_nn yz) (Eventually.of_forall fun yz hyz ↦ hsub_yz hyz)
  have hvol_Jt : volume.real Jt = t ^ 2 / 4 := by
    dsimp [Jt]
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hconst_val : ∫ _ in Jt, c_x = (1 / 5184 : ℝ) * ((2 - x) * (1 - Real.log (2 - x)))⁻¹ := by
    rw [setIntegral_const, hvol_Jt, smul_eq_mul, ← ht_eq]
    have htp : t ^ 2 * t ^ (-3 : ℝ) = t⁻¹ := by
      calc t ^ 2 * t ^ (-3 : ℝ) = t ^ ((2 : ℕ) : ℝ) * t ^ (-3 : ℝ) := by rw [Real.rpow_natCast]
        _ = t ^ (-1 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num
        _ = t⁻¹ := Real.rpow_neg_one t
    dsimp [c_x]
    calc t ^ 2 / 4 * (1 / 1296 * (t ^ (-3 : ℝ) * (1 - Real.log t)⁻¹))
        = (1 / 5184 : ℝ) * ((t ^ 2 * t ^ (-3 : ℝ)) * (1 - Real.log t)⁻¹) := by ring
      _ = (1 / 5184 : ℝ) * (t * (1 - Real.log t))⁻¹ := by rw [htp, mul_inv]
  exact hconst_val ▸ (h1.trans h2)

/-- Counterexample for Lemma 0.15 (`\label{examples2}`), part 2: without the hypothesis
`tsupport ρ ⊆ Metric.ball 0 1`, there exists a continuous, nonnegative, compactly supported,
nonzero density $\rho : \mathbb{R}^3 \to \mathbb{R}$ for which `newtonianPotential3D ρ` fails
`IsModerateDecreaseN3D 3 (tsupport ρ) (partialDeriv3 2 0 0 (newtonianPotential3D ρ))` and hence
fails `IsQuasiNormal3D (tsupport ρ) (newtonianPotential3D ρ)`. -/
theorem not_isQuasiNormal3D_newtonianPotential3D_of_continuous :
    ∃ ρ : Euclid3 → ℝ, Continuous ρ ∧ HasCompactSupport ρ ∧ (∀ q, 0 ≤ ρ q) ∧ ρ ≠ 0 ∧
      ¬ IsModerateDecreaseN3D 3 (tsupport ρ) (partialDeriv3 2 0 0 (newtonianPotential3D ρ)) ∧
      ¬ IsQuasiNormal3D (tsupport ρ) (newtonianPotential3D ρ) := by
  have hcont : Continuous counterexDensity3D := continuous_counterexDensity3D
  have hnn : ∀ q, 0 ≤ counterexDensity3D q := fun q ↦ (counterexDensity3D_bounds q).1
  have hsupp_sub : Function.support counterexDensity3D ⊆
      Metric.closedBall (0 : Euclid3) 3 ∩
        {q : Euclid3 | q 0 ≤ 2 ∧ 2 * |q 1| ≤ 2 - q 0 ∧ 2 * |q 2| ≤ 2 - q 0} := fun q hq ↦ by
    have hpos : 0 < 2 - q 0 := by
      by_contra hle; exact hq (by simp [counterexDensity3D, not_lt.mp hle])
    have hphi_ne : phiAux (2 - q 0) ≠ 0 := fun h0 ↦
      hq (by simp [counterexDensity3D, not_le.mpr hpos, h0])
    have hm1_ne : max 0 (1 - 2 * |q 1| / (2 - q 0)) ≠ 0 := fun h0 ↦
      hq (by simp [counterexDensity3D, not_le.mpr hpos, h0])
    have hm2_ne : max 0 (1 - 2 * |q 2| / (2 - q 0)) ≠ 0 := fun h0 ↦
      hq (by simp [counterexDensity3D, not_le.mpr hpos, h0])
    have ht_half : 2 - q 0 < 1 / 2 := by
      by_contra hle; push Not at hle
      exact hphi_ne (by
        dsimp [phiAux]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hpos),
          max_eq_left (by linarith), zero_mul])
    have hq1_le : 2 * |q 1| ≤ 2 - q 0 := by
      by_contra hgt; push Not at hgt
      have hdiv : 1 < 2 * |q 1| / (2 - q 0) := (one_lt_div hpos).mpr hgt
      exact hm1_ne (max_eq_left (by linarith))
    have hq2_le : 2 * |q 2| ≤ 2 - q 0 := by
      by_contra hgt; push Not at hgt
      have hdiv : 1 < 2 * |q 2| / (2 - q 0) := (one_lt_div hpos).mpr hgt
      exact hm2_ne (max_eq_left (by linarith))
    have hnorm_sq : ‖q‖ ^ 2 ≤ 3 ^ 2 := by
      rw [← vec3_eta q, norm_vec3_sq]
      have h0 : (q 0) ^ 2 ≤ 4 := by nlinarith
      have h1 : (q 1) ^ 2 ≤ 1 / 16 := by rw [← sq_abs (q 1)]; nlinarith [abs_nonneg (q 1)]
      have h2 : (q 2) ^ 2 ≤ 1 / 16 := by rw [← sq_abs (q 2)]; nlinarith [abs_nonneg (q 2)]
      nlinarith
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using
      (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hnorm_sq,
      show q 0 ≤ 2 by linarith, hq1_le, hq2_le⟩
  have hcone_closed : IsClosed
      {q : Euclid3 | q 0 ≤ 2 ∧ 2 * |q 1| ≤ 2 - q 0 ∧ 2 * |q 2| ≤ 2 - q 0} :=
    (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).inter
      ((isClosed_le (continuous_const.mul (PiLp.continuous_apply 2 _ 1).abs)
          (continuous_const.sub (PiLp.continuous_apply 2 _ 0))).inter
        (isClosed_le (continuous_const.mul (PiLp.continuous_apply 2 _ 2).abs)
          (continuous_const.sub (PiLp.continuous_apply 2 _ 0))))
  have htsupp_sub : tsupport counterexDensity3D ⊆
      Metric.closedBall (0 : Euclid3) 3 ∩
        {q : Euclid3 | q 0 ≤ 2 ∧ 2 * |q 1| ≤ 2 - q 0 ∧ 2 * |q 2| ≤ 2 - q 0} :=
    closure_minimal hsupp_sub (Metric.isClosed_closedBall.inter hcone_closed)
  have hsupp : HasCompactSupport counterexDensity3D :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 3)
      fun q hq ↦ (hsupp_sub hq).1
  have hne : counterexDensity3D ≠ 0 := fun h ↦ by
    have hval := congr_fun h (vec3 (7 / 4) 0 0)
    simp only [Pi.zero_apply] at hval
    have hlog : Real.log (1 / 4 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hphi : 0 < phiAux (2 - (7 / 4 : ℝ)) := by
      dsimp [phiAux]
      rw [ite_eq_right_iff.mpr (by norm_num), show (2 - 7 / 4 : ℝ) = 1 / 4 by norm_num,
        max_eq_right (by norm_num)]
      exact mul_pos (by norm_num) (inv_pos.mpr (by linarith))
    have hcd : 0 < counterexDensity3D (vec3 (7 / 4) 0 0) := by
      rw [counterexDensity3D_vec3_of_pos (by norm_num)]
      simp only [abs_zero, mul_zero, zero_div, sub_zero, max_eq_right zero_le_one, mul_one]
      exact hphi
    linarith
  have hnot_mod : ¬ IsModerateDecreaseN3D 3 (tsupport counterexDensity3D)
      (partialDeriv3 2 0 0 (newtonianPotential3D counterexDensity3D)) := by
    rintro ⟨C, hC, hbound⟩
    let M : ℝ := 5184 * C + Real.log (1 - Real.log (1 / 8)) + 1
    let ε : ℝ := min (1 / 32) (Real.exp (-Real.exp (max M 0)))
    have hε_pos : 0 < ε := lt_min (by norm_num) (Real.exp_pos _)
    have hε_lt : ε < 1 / 16 := (min_le_left _ _).trans_lt (by norm_num)
    have hlog_big : M < Real.log (1 - Real.log ε) := by
      have h1 : Real.log ε ≤ -Real.exp (max M 0) :=
        (Real.log_le_log hε_pos (min_le_right _ _)).trans_eq (Real.log_exp _)
      have h2 : Real.exp M < 1 - Real.log ε :=
        (Real.exp_le_exp.mpr (le_max_left M 0)).trans_lt (by linarith)
      exact (Real.lt_log_iff_exp_lt (by linarith [Real.exp_pos M])).mpr h2
    let p : Euclid3 := vec3 (2 + ε) 0 0
    have hp_compl : p ∈ (tsupport counterexDensity3D)ᶜ := fun hpK ↦ by
      have hq2 : p 0 ≤ 2 := (htsupp_sub hpK).2.1
      change 2 + ε ≤ 2 at hq2; linarith
    have hp_norm : ‖p‖ = 2 + ε := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity)]
      dsimp [p]; rw [norm_vec3_sq]; ring
    have hp1 : 1 < ‖p‖ := by linarith
    have hle := hbound p hp_compl hp1
    have hC_bound : C / ‖p‖ ^ 3 < C := by
      have h1p : 1 < ‖p‖ ^ 3 := one_lt_pow₀ hp1 (by norm_num)
      rw [div_lt_iff₀ (zero_lt_one.trans h1p)]; exact lt_mul_of_one_lt_right hC h1p
    let G : Euclid3 → ℝ := fun q ↦ counterexDensity3D q *
      ((2 * (2 + ε - q 0) ^ 2 - (q 1 ^ 2 + q 2 ^ 2)) *
        ((2 + ε - q 0) ^ 2 + (q 1 ^ 2 + q 2 ^ 2)) ^ (-(5 / 2 : ℝ)))
    have hG_nn : ∀ q : Euclid3, 0 ≤ G q := fun q ↦ by
      by_cases hq_supp : counterexDensity3D q = 0
      · simp [G, hq_supp]
      · obtain ⟨_, hq0, hq1, hq2⟩ := hsupp_sub (Function.mem_support.mpr hq_supp)
        have h1 : q 1 ^ 2 ≤ (2 - q 0) ^ 2 / 4 := by
          rw [← sq_abs (q 1)]; nlinarith [abs_nonneg (q 1)]
        have h2 : q 2 ^ 2 ≤ (2 - q 0) ^ 2 / 4 := by
          rw [← sq_abs (q 2)]; nlinarith [abs_nonneg (q 2)]
        have hnum : 0 ≤ 2 * (2 + ε - q 0) ^ 2 - (q 1 ^ 2 + q 2 ^ 2) := by nlinarith [hε_pos]
        exact mul_nonneg (hnn q) (mul_nonneg hnum (Real.rpow_nonneg (by positivity) _))
    have hG_int : Integrable G := by
      have hG_cont : ContinuousOn G (tsupport counterexDensity3D) :=
        (hcont.continuousOn.mul
          (((by fun_prop : Continuous fun q : Euclid3 ↦
              2 * (2 + ε - q 0) ^ 2 - (q 1 ^ 2 + q 2 ^ 2)).continuousOn).mul
            ((by fun_prop : Continuous fun q : Euclid3 ↦
                (2 + ε - q 0) ^ 2 + (q 1 ^ 2 + q 2 ^ 2)).continuousOn.rpow_const
              fun q hq ↦ Or.inl (add_pos_of_pos_of_nonneg
                (sq_pos_of_pos (by linarith [(htsupp_sub hq).2.1]))
                (by positivity)).ne'))).congr fun _ _ ↦ rfl
      refine (integrableOn_iff_integrable_of_support_subset
        (f := G) (s := tsupport counterexDensity3D)
        fun q hq ↦ subset_tsupport _ fun h0 ↦ hq (by simp [G, h0])).mp
        (hG_cont.integrableOn_compact hsupp)
    have hpd_eq :
        partialDeriv3 2 0 0 (newtonianPotential3D counterexDensity3D) p = ∫ q : Euclid3, G q := by
      rw [(contDiffOn_and_partialDeriv3_newtonianPotential3D hcont hsupp).2 2 0 0 hp_compl]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq ↦ by
        simp [image_eq_zero_of_notMem_tsupport hq]).trans
        (integral_congr_ae (ae_of_all _ fun q ↦ ?_))
      by_cases hq : q ∈ tsupport counterexDensity3D
      · have hpq : p ≠ q := fun h ↦ hp_compl (h ▸ hq)
        dsimp only [G]
        rw [partialDeriv3_200_pointPotential3D q p hpq]
        simp [p]
      · simp [G, image_eq_zero_of_notMem_tsupport hq]
    have hprod_eq : ∫ q : Euclid3, G q = ∫ xyz : ℝ × (ℝ × ℝ), G (vec3 xyz.1 xyz.2.1 xyz.2.2) := by
      rw [← measurePreserving_equivProdEuclid3.integral_comp
        equivProdEuclid3.measurableEmbedding G]
      exact integral_congr_ae (ae_of_all _ fun xyz ↦ by simp only [equivProdEuclid3_apply])
    let Ix : Set ℝ := Icc (2 - 1 / 8) (2 - ε)
    let Iyz : Set (ℝ × ℝ) := Icc (-(1 / 4)) (1 / 4) ×ˢ Icc (-(1 / 4)) (1 / 4)
    have hIx_le : 2 - 1 / 8 ≤ 2 - ε := by linarith
    have hGp_full : Integrable (fun xyz : ℝ × (ℝ × ℝ) ↦ G (vec3 xyz.1 xyz.2.1 xyz.2.2)) :=
      ((measurePreserving_equivProdEuclid3.integrable_comp_emb
        equivProdEuclid3.measurableEmbedding).mpr hG_int).congr
        (ae_of_all _ fun xyz ↦ by simp [Function.comp_apply, equivProdEuclid3_apply])
    have hGp_box : IntegrableOn (fun xyz : ℝ × (ℝ × ℝ) ↦ G (vec3 xyz.1 xyz.2.1 xyz.2.2))
        (Ix ×ˢ Iyz) := hGp_full.integrableOn
    have hGp_left : IntegrableOn (fun x ↦ ∫ yz in Iyz, G (vec3 x yz.1 yz.2)) Ix := by
      have h := hGp_box
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
      exact h.integral_prod_left
    have hlow_box : ∫ xyz in Ix ×ˢ Iyz, G (vec3 xyz.1 xyz.2.1 xyz.2.2) ≤
        ∫ xyz : ℝ × (ℝ × ℝ), G (vec3 xyz.1 xyz.2.1 xyz.2.2) :=
      setIntegral_le_integral hGp_full (ae_of_all _ fun _ ↦ hG_nn _)
    have hFubini1 : ∫ xyz in Ix ×ˢ Iyz, G (vec3 xyz.1 xyz.2.1 xyz.2.2) =
        ∫ x in Ix, ∫ yz in Iyz, G (vec3 x yz.1 yz.2) := by
      rw [Measure.volume_eq_prod]
      exact setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hGp_box)
    let g_lb : ℝ → ℝ := fun x ↦ (1 / 5184 : ℝ) * ((2 - x) * (1 - Real.log (2 - x)))⁻¹
    have hg_cont : ContinuousOn g_lb Ix := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.inv₀ ?_ fun x hx ↦ ?_)
      · exact (continuous_const.sub continuous_id).continuousOn.mul
          (continuousOn_const.sub (Real.continuousOn_log.comp
            (continuous_const.sub continuous_id).continuousOn
            fun x (hx : x ∈ Ix) ↦ (by linarith [hx.2] : 0 < 2 - x).ne'))
      · have htx : 0 < 2 - x := by linarith [hx.2]
        exact mul_ne_zero htx.ne' (by linarith [Real.log_neg htx (by linarith [hx.1])])
    have hpt_x : ∀ x ∈ Ix, g_lb x ≤ ∫ yz in Iyz, G (vec3 x yz.1 yz.2) := fun x hx ↦
      counterex3D_slice_lower_bound hε_pos (fun yz ↦ hG_nn (vec3 x yz.1 yz.2)) hx
    have hftc : ∫ x in Ix, g_lb x =
        (1 / 5184 : ℝ) * (Real.log (1 - Real.log ε) - Real.log (1 - Real.log (1 / 8))) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hIx_le]
      let H : ℝ → ℝ := fun x ↦ (1 / 5184 : ℝ) * Real.log (1 - Real.log (2 - x))
      have hH_deriv : ∀ x ∈ uIcc (2 - 1 / 8) (2 - ε), HasDerivAt H (g_lb x) x := fun x hx ↦ by
        rw [uIcc_of_le hIx_le] at hx
        have htx : 0 < 2 - x := by linarith [hx.2]
        have hden : 0 < 1 - Real.log (2 - x) :=
          by linarith [Real.log_neg htx (by linarith [hx.1])]
        have hd1 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) x := (hasDerivAt_id' x).const_sub 2
        have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - Real.log (2 - s)) (-((2 - x)⁻¹ * -1)) x := by
          simpa [Function.comp_def] using ((Real.hasDerivAt_log htx.ne').comp x hd1).const_sub 1
        have hd3 := ((Real.hasDerivAt_log hden.ne').comp x hd2).const_mul (1 / 5184 : ℝ)
        simpa [H, Function.comp_def, g_lb, mul_inv, mul_comm, mul_assoc, mul_left_comm] using hd3
      have hg_int : IntervalIntegrable g_lb volume (2 - 1 / 8) (2 - ε) :=
        (hg_cont.mono (by rw [uIcc_of_le hIx_le])).intervalIntegrable
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hg_int]
      dsimp [H]; rw [show 2 - (2 - ε) = ε by ring, show 2 - (2 - 1 / 8 : ℝ) = 1 / 8 by ring]; ring
    have hx_mono : ∫ x in Ix, g_lb x ≤ ∫ x in Ix, ∫ yz in Iyz, G (vec3 x yz.1 yz.2) :=
      setIntegral_mono_on hg_cont.integrableOn_Icc hGp_left measurableSet_Icc hpt_x
    have hint_ge : C + 1 / 5184 ≤ ∫ q : Euclid3, G q := by
      have h1 : C + 1 / 5184 < (1 / 5184 : ℝ) *
          (Real.log (1 - Real.log ε) - Real.log (1 - Real.log (1 / 8))) := by
        dsimp [M] at hlog_big; linarith
      linarith [h1, hftc, hx_mono, hFubini1, hlow_box, hprod_eq]
    have hpd_abs : C + 1 / 5184 ≤
        |partialDeriv3 2 0 0 (newtonianPotential3D counterexDensity3D) p| := by
      rw [hpd_eq, abs_of_nonneg (integral_nonneg hG_nn)]; exact hint_ge
    linarith
  exact ⟨counterexDensity3D, hcont, hsupp, hnn, hne, hnot_mod,
    fun hq ↦ hnot_mod (hq.2.2.2.2.2.2.2.1 2 0 0 (by omega))⟩

end Papers.arxiv_2403_09584
