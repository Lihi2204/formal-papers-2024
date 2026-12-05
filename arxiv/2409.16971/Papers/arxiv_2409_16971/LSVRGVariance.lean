module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Zimeng Wang, Xiaoming Yuan,
   Hangrui Yue, "A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth
   Convex Optimization", arXiv:2409.16971, https://arxiv.org/abs/2409.16971 (Journal of Machine
   Learning Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16971.Algorithms

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation

/-!
# L-SVRG Conditional Variance Bounds (arXiv:2409.16971)

Section 4.1 Lemma `\label{lem: bv}` and Section 3.1 mini-batch remark `\eqref{s5}` from Song,
Wang, Yuan, and Yue, *A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale
Nonsmooth Convex Optimization* (`arXiv:2409.16971v3`, bundled source `arxiv.tex`).

## Main declarations

* `Papers.arxiv_2409_16971.lsvrg_unbiased_and_variance_bound`
* `Papers.arxiv_2409_16971.lsvrg_hasVarianceReducedGrad`
* `Papers.arxiv_2409_16971.lsvrgBatch_unbiased_and_variance_bound`
* `Papers.arxiv_2409_16971.lsvrgBatch_hasVarianceReducedGrad`

## Source correspondence (`arxiv.tex`)

* Section 4.1 (`\label{se:con_alg1}`), Lemma 4.3 (`\label{lem: bv}`):
  `lsvrg_unbiased_and_variance_bound`, `lsvrg_hasVarianceReducedGrad`.
* Section 3.1, Remark 3.1 (`\eqref{s5}`) and Section 4 intro:
  `lsvrgBatch_unbiased_and_variance_bound`, `lsvrgBatch_hasVarianceReducedGrad`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset InnerProductSpace Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_16971

section LsvrgVariance

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μP : Measure Ω} {n : ℕ} {ι : Type*}

private lemma stronglyMeasurable_compositeObj_toReal [Finite ι] {f : EuclideanSpace ℝ ι → ℝ}
    {h : EuclideanSpace ℝ ι → EReal} (hf_cont : Continuous f) (hh_prop : TauCeti.IsProper h)
    (hh_lsc : LowerSemicontinuous h) {x : Ω → EuclideanSpace ℝ ι}
    (hx_meas : StronglyMeasurable[m] x) :
    StronglyMeasurable[m] (fun ω ↦ (compositeObj f h (x ω)).toReal) := by
  have := Fintype.ofFinite ι
  let _ : MeasurableSpace (EuclideanSpace ℝ ι) := borel (EuclideanSpace ℝ ι)
  have _ : BorelSpace (EuclideanSpace ℝ ι) := ⟨rfl⟩
  have hlsc : LowerSemicontinuous (compositeObj f h) :=
    (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous.add' hh_lsc fun z ↦
      EReal.continuousAt_add (.inr (hh_prop.ne_bot z)) (.inl (EReal.coe_ne_bot (f z)))
  exact ((measurable_ereal_toReal.comp hlsc.measurable).comp hx_meas.measurable).stronglyMeasurable

variable [Fintype ι]

private lemma continuous_of_hasLipschitzGrad {L : ℝ} (hL : 0 < L)
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hsm : TauCeti.HasLipschitzGrad L f g) : Continuous f ∧ Continuous g :=
  ⟨continuous_iff_continuousAt.2 fun x ↦ (hsm.hasFDerivAt x).differentiableAt.continuousAt,
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun u w ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hsm.lipschitz u w).continuous⟩

private lemma avg_norm_grad_diff_sq_le [NeZero n] {L : ℝ} (hL : 0 < L)
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f_comp i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad L (f_comp i) (g_comp i))
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {x w : EuclideanSpace ℝ ι} (hx : h x ≠ ⊤) (hw : h w ≠ ⊤) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, ‖g_comp j x - g_comp j w‖ ^ 2 ≤
      4 * L * (((compositeObj (avgObj f_comp) h x).toReal -
          (compositeObj (avgObj f_comp) h xStar).toReal) +
        ((compositeObj (avgObj f_comp) h w).toReal -
          (compositeObj (avgObj f_comp) h xStar).toReal)) := by
  have hyoung (j : Fin n) : ‖g_comp j x - g_comp j w‖ ^ 2 ≤
      2 * ‖g_comp j x - g_comp j xStar‖ ^ 2 + 2 * ‖g_comp j w - g_comp j xStar‖ ^ 2 := by
    have htri : ‖g_comp j x - g_comp j w‖ ≤ ‖g_comp j x - g_comp j xStar‖ +
        ‖g_comp j w - g_comp j xStar‖ := by
      simpa only [sub_sub_sub_cancel_right] using
        norm_sub_le (g_comp j x - g_comp j xStar) (g_comp j w - g_comp j xStar)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖g_comp j x - g_comp j xStar‖ - ‖g_comp j w - g_comp j xStar‖)]
  have hsum := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hyoung j) (inv_nonneg.2 (Nat.cast_nonneg n))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hx_bd := avg_norm_grad_sub_sq_le hL hf_conv hf_smooth hh_prop hh_conv hmin hx
  have hw_bd := avg_norm_grad_sub_sq_le hL hf_conv hf_smooth hh_prop hh_conv hmin hw
  linarith

private lemma integrable_comp_grads_of_compositeObj [IsProbabilityMeasure μP] [NeZero n]
    {L : ℝ} (hL : 0 < L) {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f_comp i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad L (f_comp i) (g_comp i))
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hm : m ≤ mΩ) {x : Ω → EuclideanSpace ℝ ι} (hx_meas : StronglyMeasurable[m] x)
    (hx_top : ∀ ω, h (x ω) ≠ ⊤)
    (hx_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x ω)).toReal) μP) :
    (∀ j, Integrable (fun ω ↦ ‖g_comp j (x ω) - g_comp j xStar‖ ^ 2) μP) ∧
      (∀ j, Integrable (fun ω ↦ g_comp j (x ω)) μP) ∧
      (∀ S : Finset (Fin n), Integrable (fun ω ↦ subsampleGrad g_comp S (x ω)) μP) := by
  have hgc (j : Fin n) : Continuous (g_comp j) :=
    (continuous_of_hasLipschitzGrad hL (hf_smooth j)).2
  have hF_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x ω)).toReal -
      (compositeObj (avgObj f_comp) h xStar).toReal) μP :=
    hx_int.sub (integrable_const (compositeObj (avgObj f_comp) h xStar).toReal)
  have hsq (j : Fin n) : Integrable (fun ω ↦ ‖g_comp j (x ω) - g_comp j xStar‖ ^ 2) μP := by
    refine (hF_int.const_mul (2 * (n : ℝ) * L)).mono'
      (((continuous_norm.pow 2).comp ((hgc j).sub continuous_const)).comp_aestronglyMeasurable
        (hx_meas.mono hm).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hlem := avg_norm_grad_sub_sq_le hL hf_conv hf_smooth hh_prop hh_conv hmin (hx_top ω)
    have hsingle : ‖g_comp j (x ω) - g_comp j xStar‖ ^ 2 ≤
        ∑ i : Fin n, ‖g_comp i (x ω) - g_comp i xStar‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin n ↦ ‖g_comp i (x ω) - g_comp i xStar‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
    have hmul := mul_le_mul_of_nonneg_left hlem hn_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
    exact hsingle.trans (hmul.trans_eq (by ring))
  have hcomp (j : Fin n) : Integrable (fun ω ↦ g_comp j (x ω)) μP := by
    have hsub : Integrable (fun ω ↦ g_comp j (x ω) - g_comp j xStar) μP := by
      refine ((hsq j).add (integrable_const (1 : ℝ))).mono'
        (((hgc j).sub continuous_const).comp_aestronglyMeasurable
          (hx_meas.mono hm).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖g_comp j (x ω) - g_comp j xStar‖ - 1)]
    exact (hsub.add (integrable_const (g_comp j xStar))).congr
      (Eventually.of_forall fun ω ↦ by simp)
  refine ⟨hsq, hcomp, fun S ↦ ?_⟩
  exact ((integrable_finsetSum S fun j _ ↦ hcomp j).smul (#S : ℝ)⁻¹).congr
    (Eventually.of_forall fun _ ↦ rfl)

private lemma integrable_lsvrgBatch_err_sq [IsProbabilityMeasure μP] [NeZero n]
    {L : ℝ} (hL : 0 < L) {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f_comp i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad L (f_comp i) (g_comp i))
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hm : m ≤ mΩ) {x w : Ω → EuclideanSpace ℝ ι}
    (hx_meas : StronglyMeasurable[m] x) (hw_meas : StronglyMeasurable[m] w)
    (hx_top : ∀ ω, h (x ω) ≠ ⊤) (hw_top : ∀ ω, h (w ω) ≠ ⊤)
    (hx_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x ω)).toReal) μP)
    (hw_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w ω)).toReal) μP)
    (B : Finset (Fin n)) :
    Integrable (fun ω ↦ ‖lsvrgBatchGrad g_comp B (x ω) (w ω) - avgGrad g_comp (x ω)‖ ^ 2) μP := by
  have hgc (j : Fin n) : Continuous (g_comp j) :=
    (continuous_of_hasLipschitzGrad hL (hf_smooth j)).2
  have hcont_sub (S : Finset (Fin n)) : Continuous (subsampleGrad g_comp S) :=
    (continuous_finsetSum S fun j _ ↦ hgc j).const_smul (#S : ℝ)⁻¹
  have hcont_avg : Continuous (avgGrad g_comp) :=
    (continuous_finsetSum Finset.univ fun j _ ↦ hgc j).const_smul (n : ℝ)⁻¹
  have hxm := hx_meas.mono hm; have hwm := hw_meas.mono hm
  have haes : AEStronglyMeasurable
      (fun ω ↦ ‖lsvrgBatchGrad g_comp B (x ω) (w ω) - avgGrad g_comp (x ω)‖ ^ 2) μP :=
    ((continuous_norm.pow 2).comp_stronglyMeasurable
      (((((hcont_sub B).comp_stronglyMeasurable hxm).sub
        ((hcont_sub B).comp_stronglyMeasurable hwm)).add
        (hcont_avg.comp_stronglyMeasurable hwm)).sub
        (hcont_avg.comp_stronglyMeasurable hxm))).aestronglyMeasurable
  have hx_g := (integrable_comp_grads_of_compositeObj hL hf_conv hf_smooth hh_prop hh_conv hmin hm
    hx_meas hx_top hx_int).1
  have hw_g := (integrable_comp_grads_of_compositeObj hL hf_conv hf_smooth hh_prop hh_conv hmin hm
    hw_meas hw_top hw_int).1
  have hsum_int : Integrable (fun ω ↦ ∑ j : Fin n,
      (‖g_comp j (x ω) - g_comp j xStar‖ ^ 2 + ‖g_comp j (w ω) - g_comp j xStar‖ ^ 2)) μP :=
    integrable_finsetSum Finset.univ fun j _ ↦ (hx_g j).add (hw_g j)
  refine (hsum_int.const_mul 8).mono' haes (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hS_bd (S : Finset (Fin n)) (z : EuclideanSpace ℝ ι) :
      ‖subsampleGrad g_comp S z - subsampleGrad g_comp S xStar‖ ^ 2 ≤
        ∑ j : Fin n, ‖g_comp j z - g_comp j xStar‖ ^ 2 := by
    by_cases hS : S.Nonempty
    · have hcard : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.2 hS.card_pos
      have hrew : subsampleGrad g_comp S z - subsampleGrad g_comp S xStar =
          (#S : ℝ)⁻¹ • ∑ j ∈ S, (g_comp j z - g_comp j xStar) := by
        simp only [subsampleGrad_def, ← smul_sub, ← Finset.sum_sub_distrib]
      rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hcard.le), mul_pow]
      have hcs : ‖∑ j ∈ S, (g_comp j z - g_comp j xStar)‖ ^ 2 ≤
          (#S : ℝ) * ∑ j ∈ S, ‖g_comp j z - g_comp j xStar‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S _) 2).trans
          (sq_sum_le_card_mul_sum_sq (s := S) (f := fun j ↦ ‖g_comp j z - g_comp j xStar‖))
      have h1 : ((#S : ℝ)⁻¹) ^ 2 * ‖∑ j ∈ S, (g_comp j z - g_comp j xStar)‖ ^ 2 ≤
          (#S : ℝ)⁻¹ * ∑ j ∈ S, ‖g_comp j z - g_comp j xStar‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hcard.ne'])
      exact h1.trans ((mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 hS.card_pos))).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _))
    · rw [Finset.not_nonempty_iff_eq_empty.1 hS]
      simpa [subsampleGrad_def] using
        Finset.sum_nonneg fun (j : Fin n) (_ : j ∈ Finset.univ) ↦
          sq_nonneg ‖g_comp j z - g_comp j xStar‖
  have hsplit : lsvrgBatchGrad g_comp B (x ω) (w ω) - avgGrad g_comp (x ω) =
      ((subsampleGrad g_comp B (x ω) - subsampleGrad g_comp B xStar) -
        (subsampleGrad g_comp B (w ω) - subsampleGrad g_comp B xStar)) -
      ((subsampleGrad g_comp Finset.univ (x ω) - subsampleGrad g_comp Finset.univ xStar) -
        (subsampleGrad g_comp Finset.univ (w ω) - subsampleGrad g_comp Finset.univ xStar)) := by
    simp only [lsvrgBatchGrad_def, subsampleGrad_univ]; abel
  have h4 (a b c d : EuclideanSpace ℝ ι) :
      ‖(a - b) - (c - d)‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
    have htri : ‖(a - b) - (c - d)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
      linarith [norm_sub_le (a - b) (c - d), norm_sub_le a b, norm_sub_le c d]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖c‖ - ‖d‖),
      sq_nonneg (‖a‖ + ‖b‖ - (‖c‖ + ‖d‖))]
  rw [hsplit]
  have hadd : ∑ j : Fin n, ‖g_comp j (x ω) - g_comp j xStar‖ ^ 2 +
      ∑ j : Fin n, ‖g_comp j (w ω) - g_comp j xStar‖ ^ 2 =
      ∑ j : Fin n, (‖g_comp j (x ω) - g_comp j xStar‖ ^ 2 +
        ‖g_comp j (w ω) - g_comp j xStar‖ ^ 2) := (Finset.sum_add_distrib).symm
  linarith [h4 (subsampleGrad g_comp B (x ω) - subsampleGrad g_comp B xStar)
    (subsampleGrad g_comp B (w ω) - subsampleGrad g_comp B xStar)
    (subsampleGrad g_comp Finset.univ (x ω) - subsampleGrad g_comp Finset.univ xStar)
    (subsampleGrad g_comp Finset.univ (w ω) - subsampleGrad g_comp Finset.univ xStar),
    hS_bd B (x ω), hS_bd B (w ω), hS_bd Finset.univ (x ω), hS_bd Finset.univ (w ω)]

/-- Conditional unbiasedness and second-moment variance bound for the single-sample L-SVRG
gradient estimator under convex `L`-smooth components. -/
theorem lsvrg_unbiased_and_variance_bound [IsProbabilityMeasure μP] [NeZero n] (hm : m ≤ mΩ)
    {L : ℝ} (hL : 0 < L) {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f_comp i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad L (f_comp i) (g_comp i))
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {x w : Ω → EuclideanSpace ℝ ι}
    (hx_meas : StronglyMeasurable[m] x) (hw_meas : StronglyMeasurable[m] w)
    (hx_top : ∀ ω, h (x ω) ≠ ⊤) (hw_top : ∀ ω, h (w ω) ≠ ⊤)
    (hx_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x ω)).toReal) μP)
    (hw_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w ω)).toReal) μP)
    {idx : Ω → Fin n} (hidx : Measurable idx)
    (hind : Indep (MeasurableSpace.comap idx inferInstance) m μP)
    (hunif : ∀ j : Fin n, μP (idx ⁻¹' {j}) = (n : ENNReal)⁻¹) :
    let v : Ω → EuclideanSpace ℝ ι := fun ω ↦ lsvrgGrad g_comp (idx ω) (x ω) (w ω)
    μP[v | m] =ᵐ[μP] (fun ω ↦ avgGrad g_comp (x ω)) ∧
      μP[fun ω ↦ ‖v ω - avgGrad g_comp (x ω)‖ ^ 2 | m] ≤ᵐ[μP]
        fun ω ↦ 4 * L *
          (((compositeObj (avgObj f_comp) h (x ω)).toReal -
              (compositeObj (avgObj f_comp) h xStar).toReal) +
            ((compositeObj (avgObj f_comp) h (w ω)).toReal -
              (compositeObj (avgObj f_comp) h xStar).toReal)) := by
  dsimp only
  have hgc (j : Fin n) : Continuous (g_comp j) :=
    (continuous_of_hasLipschitzGrad hL (hf_smooth j)).2
  have havg_c : Continuous (avgGrad g_comp) :=
    (continuous_finsetSum Finset.univ fun j _ ↦ hgc j).const_smul (n : ℝ)⁻¹
  have hx_i := integrable_comp_grads_of_compositeObj hL hf_conv hf_smooth hh_prop hh_conv hmin hm
    hx_meas hx_top hx_int
  have hw_i := integrable_comp_grads_of_compositeObj hL hf_conv hf_smooth hh_prop hh_conv hmin hm
    hw_meas hw_top hw_int
  have hw_avg : Integrable (fun ω ↦ avgGrad g_comp (w ω)) μP := by
    simpa only [subsampleGrad_univ] using hw_i.2.2 Finset.univ
  have hunb_ce := condExp_indep_uniform hm hidx hind hunif
    (g := fun j ω ↦ lsvrgGrad g_comp j (x ω) (w ω))
    (fun j ↦ (((hgc j).comp_stronglyMeasurable hx_meas).sub
      ((hgc j).comp_stronglyMeasurable hw_meas)).add (havg_c.comp_stronglyMeasurable hw_meas))
    (fun j ↦ ((hx_i.2.1 j).sub (hw_i.2.1 j)).add hw_avg)
  have hvar_int (j : Fin n) :
      Integrable (fun ω ↦ ‖lsvrgGrad g_comp j (x ω) (w ω) - avgGrad g_comp (x ω)‖ ^ 2) μP := by
    simpa only [lsvrgBatchGrad_singleton] using integrable_lsvrgBatch_err_sq hL hf_conv
      hf_smooth hh_prop hh_conv hmin hm hx_meas hw_meas hx_top hw_top hx_int hw_int {j}
  have hvar_ce := condExp_indep_uniform hm hidx hind hunif
    (g := fun j ω ↦ ‖lsvrgGrad g_comp j (x ω) (w ω) - avgGrad g_comp (x ω)‖ ^ 2)
    (fun j ↦ (continuous_norm.pow 2).comp_stronglyMeasurable
      (((((hgc j).comp_stronglyMeasurable hx_meas).sub
        ((hgc j).comp_stronglyMeasurable hw_meas)).add
        (havg_c.comp_stronglyMeasurable hw_meas)).sub (havg_c.comp_stronglyMeasurable hx_meas)))
    hvar_int
  refine ⟨?_, ?_⟩
  · filter_upwards [hunb_ce] with ω hω
    rw [hω]
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    simp only [lsvrgGrad_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_add, smul_sub, ← avgGrad_def]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn, one_smul, sub_add_cancel]
  · filter_upwards [hvar_ce] with ω hω
    rw [hω, smul_eq_mul]
    let u : Fin n → EuclideanSpace ℝ ι := fun j ↦ g_comp j (x ω) - g_comp j (w ω)
    have hrew (j : Fin n) : lsvrgGrad g_comp j (x ω) (w ω) - avgGrad g_comp (x ω) =
        u j - (n : ℝ)⁻¹ • ∑ i : Fin n, u i := by
      simp only [lsvrgGrad_def, u, Finset.sum_sub_distrib, smul_sub, ← avgGrad_def]; abel
    simp_rw [hrew]
    exact (avg_norm_sub_avg_sq_le u).trans
      (avg_norm_grad_diff_sq_le hL hf_conv hf_smooth hh_prop hh_conv hmin (hx_top ω) (hw_top ω))

omit [Fintype ι] in
private lemma integrable_comp_fin {E : Type*} [NormedAddCommGroup E] {idx : Ω → Fin n}
    (hidx : Measurable idx) (g : Fin n → Ω → E) (hg : ∀ j, Integrable (g j) μP) :
    Integrable (fun ω ↦ g (idx ω) ω) μP := by
  have hdecomp : (fun ω ↦ g (idx ω) ω) =
      fun ω ↦ ∑ j : Fin n, (idx ⁻¹' ({j} : Set (Fin n))).indicator (g j) ω := by
    ext ω; rw [Finset.sum_eq_single (idx ω)]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdecomp]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    (hg j).indicator (hidx (measurableSet_singleton j))

/-- Packages the single-sample L-SVRG variance bound and Bernoulli reference-point refresh into
`HasVarianceReducedGrad` with constants `a = b = 4 L` and `c = γ = p`. -/
theorem lsvrg_hasVarianceReducedGrad [IsProbabilityMeasure μP] [NeZero n] {ℱ : Filtration ℕ mΩ}
    {L p : ℝ} (hL : 0 < L) (hp0 : 0 < p) (hp1 : p ≤ 1)
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f_comp i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad L (f_comp i) (g_comp i))
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {x w : ℕ → Ω → EuclideanSpace ℝ ι} {idx : ℕ → Ω → Fin n} {refresh : ℕ → Ω → Bool}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k))
    (hx_top : ∀ k ω, h (x k ω) ≠ ⊤) (hw₀_top : ∀ ω, h (w 0 ω) ≠ ⊤)
    (hx_int : ∀ k, Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x k ω)).toReal) μP)
    (hw₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w 0 ω)).toReal) μP)
    (hidx_meas : ∀ k, Measurable (idx k))
    (hidx_ind : ∀ k, Indep (MeasurableSpace.comap (idx k) inferInstance) (ℱ k) μP)
    (hidx_unif : ∀ k (j : Fin n), μP (idx k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (href_meas : ∀ k, Measurable (refresh k))
    (href_ind : ∀ k, Indep (MeasurableSpace.comap (refresh k) inferInstance) (ℱ k) μP)
    (href_prob : ∀ k, μP (refresh k ⁻¹' {true}) = ENNReal.ofReal p)
    (hw_step : ∀ k ω, w (k + 1) ω = if refresh k ω then x k ω else w k ω) :
    HasVarianceReducedGrad μP ℱ (avgObj f_comp) (avgGrad g_comp) h xStar x
      (fun k ω ↦ lsvrgGrad g_comp (idx k ω) (x k ω) (w k ω))
      (fun k ω ↦ (compositeObj (avgObj f_comp) h (w k ω)).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal)
      (4 * L) (4 * L) p p := by
  have hf_cont : Continuous (avgObj f_comp) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_of_hasLipschitzGrad hL (hf_smooth j)).1)
  have hw_top : ∀ k ω, h (w k ω) ≠ ⊤ := fun k ↦ by
    induction k with
    | zero => exact hw₀_top
    | succ k ih =>
      intro ω
      rw [hw_step k ω]
      split_ifs
      exacts [hx_top k ω, ih ω]
  have hw_int : ∀ k, Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w k ω)).toReal) μP :=
    fun k ↦ by
      induction k with
      | zero => exact hw₀_int
      | succ k ih =>
        refine ((hx_int k).norm.add ih.norm).mono'
          ((stronglyMeasurable_compositeObj_toReal hf_cont hh_prop hh_lsc (hw_meas (k + 1))).mono
            (ℱ.le (k + 1))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        rw [hw_step k ω]
        dsimp only [Pi.add_apply]
        split_ifs <;> linarith [norm_nonneg
          (compositeObj (avgObj f_comp) h (x k ω)).toReal, norm_nonneg
          (compositeObj (avgObj f_comp) h (w k ω)).toReal]
  have hFx_m (k : ℕ) : StronglyMeasurable[ℱ k]
      (fun ω ↦ (compositeObj (avgObj f_comp) h (x k ω)).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal) :=
    (stronglyMeasurable_compositeObj_toReal hf_cont hh_prop hh_lsc (hx_meas k)).sub
      stronglyMeasurable_const
  have hξ_m (k : ℕ) : StronglyMeasurable[ℱ k]
      (fun ω ↦ (compositeObj (avgObj f_comp) h (w k ω)).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal) :=
    (stronglyMeasurable_compositeObj_toReal hf_cont hh_prop hh_lsc (hw_meas k)).sub
      stronglyMeasurable_const
  have hlem (k : ℕ) := lsvrg_unbiased_and_variance_bound (ℱ.le k) hL hf_conv hf_smooth hh_prop
    hh_conv hmin (hx_meas k) (hw_meas k) (hx_top k) (hw_top k) (hx_int k) (hw_int k)
    (hidx_meas k) (hidx_ind k) (hidx_unif k)
  refine hasVarianceReducedGrad_iff.2 ⟨by positivity, by positivity, hp0.le, hp0, hp1,
    fun k ω ↦ compositeObj_toReal_sub_nonneg hh_prop hmin (hw_top k ω),
    fun k ↦ ⟨hx_meas k, hξ_m k⟩, fun k ↦ ?_, fun k ↦ (hlem k).1,
    fun k ↦ by filter_upwards [(hlem k).2] with ω hω; linarith, fun k ↦ ?_⟩
  · have hx_i := integrable_comp_grads_of_compositeObj hL hf_conv hf_smooth hh_prop hh_conv hmin
      (ℱ.le k) (hx_meas k) (hx_top k) (hx_int k)
    have hw_i := integrable_comp_grads_of_compositeObj hL hf_conv hf_smooth hh_prop hh_conv hmin
      (ℱ.le k) (hw_meas k) (hw_top k) (hw_int k)
    have hx_avg : Integrable (fun ω ↦ avgGrad g_comp (x k ω)) μP := by
      simpa only [subsampleGrad_univ] using hx_i.2.2 Finset.univ
    have hw_avg : Integrable (fun ω ↦ avgGrad g_comp (w k ω)) μP := by
      simpa only [subsampleGrad_univ] using hw_i.2.2 Finset.univ
    have hvar_int (j : Fin n) :
        Integrable (fun ω ↦ ‖lsvrgGrad g_comp j (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ^ 2)
          μP := by
      simpa only [lsvrgBatchGrad_singleton] using integrable_lsvrgBatch_err_sq hL hf_conv
        hf_smooth hh_prop hh_conv hmin (ℱ.le k) (hx_meas k) (hw_meas k) (hx_top k) (hw_top k)
        (hx_int k) (hw_int k) {j}
    refine ⟨integrable_comp_fin (hidx_meas k) (fun j ω ↦ lsvrgGrad g_comp j (x k ω) (w k ω))
        fun j ↦ ((hx_i.2.1 j).sub (hw_i.2.1 j)).add hw_avg,
      hx_avg,
      integrable_comp_fin (hidx_meas k)
        (fun j ω ↦ ‖lsvrgGrad g_comp j (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ^ 2) hvar_int,
      (hw_int k).sub (integrable_const _), hx_int k⟩
  · have hrew : (fun ω ↦ (compositeObj (avgObj f_comp) h (w (k + 1) ω)).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal) =
      fun ω ↦ if refresh k ω then (compositeObj (avgObj f_comp) h (x k ω)).toReal -
          (compositeObj (avgObj f_comp) h xStar).toReal
        else (compositeObj (avgObj f_comp) h (w k ω)).toReal -
          (compositeObj (avgObj f_comp) h xStar).toReal :=
      funext fun ω ↦ by rw [hw_step k ω]; split_ifs <;> rfl
    rw [hrew]
    filter_upwards [condExp_indep_bernoulli (ℱ.le k) (href_meas k) (href_ind k) hp0.le (href_prob k)
      (hFx_m k) (hξ_m k) ((hx_int k).sub (integrable_const _))
      ((hw_int k).sub (integrable_const _))] with ω hω
    linarith

omit [Fintype ι] in
private lemma condExp_indep_uniform_finset {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsProbabilityMeasure μP] (hm : m ≤ mΩ) (P : Finset α) {ℬ : Ω → α} (hℬ : Measurable ℬ)
    (hind : Indep (MeasurableSpace.comap ℬ inferInstance) m μP)
    (hmem : ∀ ω, ℬ ω ∈ P) (hunif : ∀ S ∈ P, μP (ℬ ⁻¹' {S}) = (#P : ENNReal)⁻¹)
    {g : α → Ω → E} (hg_meas : ∀ S ∈ P, StronglyMeasurable[m] (g S))
    (hg_int : ∀ S ∈ P, Integrable (g S) μP) :
    μP[fun ω ↦ g (ℬ ω) ω | m] =ᵐ[μP] fun ω ↦ (#P : ℝ)⁻¹ • ∑ S ∈ P, g S ω := by
  classical
  have hdecomp : (fun ω ↦ g (ℬ ω) ω) = ∑ S ∈ P, (ℬ ⁻¹' ({S} : Set α)).indicator (g S) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (ℬ ω)]
    · simp
    · intro S _ hne; simp [hne.symm]
    · intro h; exact absurd (hmem ω) h
  have hsum := condExp_finsetSum (s := P)
    (fun S hS ↦ (hg_int S hS).indicator (hℬ (measurableSet_singleton S))) m
  have hbranch (S : α) (hS : S ∈ P) :
      μP[(ℬ ⁻¹' ({S} : Set α)).indicator (g S) | m] =ᵐ[μP] fun ω ↦ (#P : ℝ)⁻¹ • g S ω := by
    set A : Set Ω := ℬ ⁻¹' ({S} : Set α)
    have hA : MeasurableSet[MeasurableSpace.comap ℬ inferInstance] A :=
      ⟨{S}, measurableSet_singleton S, rfl⟩
    have heq : A.indicator (g S) = (A.indicator (fun _ ↦ (1 : ℝ))) • g S := by
      ext ω; by_cases hω : ω ∈ A <;> simp [hω]
    have hpull := condExp_smul_of_aestronglyMeasurable_right
      ((integrable_const (1 : ℝ)).indicator (hℬ.comap_le A hA))
      (heq ▸ (hg_int S hS).indicator (hℬ.comap_le A hA)) (hg_meas S hS).aestronglyMeasurable
    have hindep := condExp_indep_eq hℬ.comap_le hm
      ((stronglyMeasurable_const :
        StronglyMeasurable[MeasurableSpace.comap ℬ inferInstance] (fun _ : Ω ↦ (1 : ℝ))).indicator
        hA) hind
    rw [heq]
    filter_upwards [hpull, hindep] with ω h1 h2
    change μP[(A.indicator fun _ ↦ (1 : ℝ)) • g S | m] ω = (#P : ℝ)⁻¹ • g S ω
    rw [h1]
    change μP[A.indicator (fun _ ↦ (1 : ℝ)) | m] ω • g S ω = (#P : ℝ)⁻¹ • g S ω
    rw [h2]
    change (∫ x, A.indicator (1 : Ω → ℝ) x ∂μP) • g S ω = (#P : ℝ)⁻¹ • g S ω
    rw [integral_indicator_one (hℬ.comap_le A hA), Measure.real, hunif S hS, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hall := (ae_ball_iff P.countable_toSet).2 fun S hS ↦ hbranch S hS
  rw [hdecomp]
  filter_upwards [hsum, hall] with ω h1 h2
  rw [h1, Finset.sum_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun S hS ↦ h2 S hS

omit [Fintype ι] in
private lemma powersetCard_avg_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (u : Fin n → E) :
    let P := Finset.powersetCard b (Finset.univ : Finset (Fin n))
    (#P : ℝ)⁻¹ • ∑ B ∈ P, (b : ℝ)⁻¹ • ∑ i ∈ B, u i = (n : ℝ)⁻¹ • ∑ i : Fin n, u i := by
  dsimp only; set P := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  have hcard_filter (i : Fin n) : #(P.filter fun B ↦ i ∈ B) = (n - 1).choose (b - 1) := by
    have hbij : #(P.filter fun B ↦ i ∈ B) =
        #(Finset.powersetCard (b - 1) ((Finset.univ : Finset (Fin n)).erase i)) :=
      Finset.card_bij (fun B _ ↦ B.erase i)
        (fun B hB ↦ by
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hB; rw [Finset.mem_powersetCard]
          exact ⟨fun j hj ↦ Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hj).1, Finset.mem_univ j⟩,
            by rw [Finset.card_erase_of_mem hB.2, hB.1.2]⟩)
        (fun B₁ hB₁ B₂ hB₂ heq ↦ by
          rw [Finset.mem_filter] at hB₁ hB₂
          rw [← Finset.insert_erase hB₁.2, ← Finset.insert_erase hB₂.2, heq])
        (fun A hA ↦ by
          rw [Finset.mem_powersetCard] at hA
          have hiA : i ∉ A := fun hi ↦ (Finset.mem_erase.1 (hA.1 hi)).1 rfl
          refine ⟨insert i A, ?_, Finset.erase_insert hiA⟩
          rw [Finset.mem_filter, Finset.mem_powersetCard]
          exact ⟨⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hiA, hA.2]; omega⟩,
            Finset.mem_insert_self i A⟩)
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
  have hswap : ∑ B ∈ P, ∑ i ∈ B, u i = ((n - 1).choose (b - 1) : ℝ) • ∑ i : Fin n, u i := by
    calc ∑ B ∈ P, ∑ i ∈ B, u i
        = ∑ B ∈ P, ∑ i : Fin n, if i ∈ B then u i else 0 :=
          Finset.sum_congr rfl fun B _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : Fin n, ∑ B ∈ P, if i ∈ B then u i else 0 := Finset.sum_comm
      _ = ∑ i : Fin n, (#(P.filter fun B ↦ i ∈ B) : ℝ) • u i := Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, Nat.cast_smul_eq_nsmul]
      _ = ((n - 1).choose (b - 1) : ℝ) • ∑ i : Fin n, u i := by
          simp_rw [hcard_filter, Finset.smul_sum]
  have habs : n * (n - 1).choose (b - 1) = n.choose b * b := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (b - 1)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hb1] at h
  have hcardP : #P = n.choose b := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hchoose_pos : (0 : ℝ) < (n.choose b : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hbn)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hcoeff : (#P : ℝ)⁻¹ * (b : ℝ)⁻¹ * ((n - 1).choose (b - 1) : ℝ) = (n : ℝ)⁻¹ := by
    rw [hcardP]
    have habsR : (n : ℝ) * ((n - 1).choose (b - 1) : ℝ) = (n.choose b : ℝ) * (b : ℝ) := by
      exact_mod_cast habs
    field_simp [hchoose_pos.ne', hb_pos.ne', hn_pos.ne']; linarith
  rw [← Finset.smul_sum, hswap, smul_smul, smul_smul, hcoeff]

/-- Conditional unbiasedness and second-moment variance bound for the mini-batch L-SVRG gradient
estimator when a fixed-size nonempty batch `ℬ` of size `b` (`1 ≤ b ≤ n`) is sampled uniformly
without replacement and independently of `m`. -/
theorem lsvrgBatch_unbiased_and_variance_bound [IsProbabilityMeasure μP] [NeZero n] (hm : m ≤ mΩ)
    {L : ℝ} (hL : 0 < L) {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f_comp i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad L (f_comp i) (g_comp i))
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {x w : Ω → EuclideanSpace ℝ ι}
    (hx_meas : StronglyMeasurable[m] x) (hw_meas : StronglyMeasurable[m] w)
    (hx_top : ∀ ω, h (x ω) ≠ ⊤) (hw_top : ∀ ω, h (w ω) ≠ ⊤)
    (hx_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x ω)).toReal) μP)
    (hw_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w ω)).toReal) μP)
    {ℬ : Ω → Finset (Fin n)} (hℬ : Measurable ℬ)
    (hind : Indep (MeasurableSpace.comap ℬ inferInstance) m μP)
    (hℬ_mem : ∀ ω, ℬ ω ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)))
    (hunif : ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
      μP (ℬ ⁻¹' {B}) = (Nat.choose n b : ENNReal)⁻¹) :
    let v : Ω → EuclideanSpace ℝ ι := fun ω ↦ lsvrgBatchGrad g_comp (ℬ ω) (x ω) (w ω)
    μP[v | m] =ᵐ[μP] (fun ω ↦ avgGrad g_comp (x ω)) ∧
      μP[fun ω ↦ ‖v ω - avgGrad g_comp (x ω)‖ ^ 2 | m] ≤ᵐ[μP]
        fun ω ↦ 4 * L *
          (((compositeObj (avgObj f_comp) h (x ω)).toReal -
              (compositeObj (avgObj f_comp) h xStar).toReal) +
            ((compositeObj (avgObj f_comp) h (w ω)).toReal -
              (compositeObj (avgObj f_comp) h xStar).toReal)) := by
  dsimp only
  set P := Finset.powersetCard b (Finset.univ : Finset (Fin n))
  have hcardP : #P = n.choose b := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hP_pos : 0 < #P := by rw [hcardP]; exact Nat.choose_pos hbn
  have hgc (j : Fin n) : Continuous (g_comp j) :=
    (continuous_of_hasLipschitzGrad hL (hf_smooth j)).2
  have hcont_sub (S : Finset (Fin n)) : Continuous (subsampleGrad g_comp S) :=
    (continuous_finsetSum S fun j _ ↦ hgc j).const_smul (#S : ℝ)⁻¹
  have hcont_avg : Continuous (avgGrad g_comp) :=
    (continuous_finsetSum Finset.univ fun j _ ↦ hgc j).const_smul (n : ℝ)⁻¹
  have hx_i := integrable_comp_grads_of_compositeObj hL hf_conv hf_smooth hh_prop hh_conv hmin hm
    hx_meas hx_top hx_int
  have hw_i := integrable_comp_grads_of_compositeObj hL hf_conv hf_smooth hh_prop hh_conv hmin hm
    hw_meas hw_top hw_int
  have hunb_ce := condExp_indep_uniform_finset hm P hℬ hind hℬ_mem
    (fun B hB ↦ by rw [hcardP]; exact hunif B hB)
    (g := fun B ω ↦ lsvrgBatchGrad g_comp B (x ω) (w ω))
    (fun B _ ↦ (((hcont_sub B).comp_stronglyMeasurable hx_meas).sub
      ((hcont_sub B).comp_stronglyMeasurable hw_meas)).add
      (hcont_avg.comp_stronglyMeasurable hw_meas))
    (fun B _ ↦ ((hx_i.2.2 B).sub (hw_i.2.2 B)).add
      (by simpa only [subsampleGrad_univ] using hw_i.2.2 Finset.univ))
  have hvar_ce := condExp_indep_uniform_finset hm P hℬ hind hℬ_mem
    (fun B hB ↦ by rw [hcardP]; exact hunif B hB)
    (g := fun B ω ↦ ‖lsvrgBatchGrad g_comp B (x ω) (w ω) - avgGrad g_comp (x ω)‖ ^ 2)
    (fun B _ ↦ (continuous_norm.pow 2).comp_stronglyMeasurable
      (((((hcont_sub B).comp_stronglyMeasurable hx_meas).sub
        ((hcont_sub B).comp_stronglyMeasurable hw_meas)).add
        (hcont_avg.comp_stronglyMeasurable hw_meas)).sub
        (hcont_avg.comp_stronglyMeasurable hx_meas)))
    (fun B _ ↦ integrable_lsvrgBatch_err_sq hL hf_conv hf_smooth hh_prop hh_conv hmin hm
      hx_meas hw_meas hx_top hw_top hx_int hw_int B)
  refine ⟨?_, ?_⟩
  · filter_upwards [hunb_ce] with ω hω
    rw [hω]
    have hPne : (#P : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hP_pos.ne'
    calc (#P : ℝ)⁻¹ • ∑ B ∈ P, lsvrgBatchGrad g_comp B (x ω) (w ω)
        = (#P : ℝ)⁻¹ • ∑ B ∈ P, (b : ℝ)⁻¹ • ∑ j ∈ B, (g_comp j (x ω) - g_comp j (w ω)) +
            (#P : ℝ)⁻¹ • ∑ _B ∈ P, avgGrad g_comp (w ω) := by
          rw [← smul_add, ← Finset.sum_add_distrib]
          refine congrArg _ (Finset.sum_congr rfl fun B hB ↦ ?_)
          rw [lsvrgBatchGrad_def, subsampleGrad_def, subsampleGrad_def,
            (Finset.mem_powersetCard.1 hB).2, ← smul_sub, ← Finset.sum_sub_distrib]
      _ = (n : ℝ)⁻¹ • ∑ j : Fin n, (g_comp j (x ω) - g_comp j (w ω)) + avgGrad g_comp (w ω) := by
          rw [powersetCard_avg_eq hb1 hbn, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
            smul_smul, inv_mul_cancel₀ hPne, one_smul]
      _ = avgGrad g_comp (x ω) := by
          rw [Finset.sum_sub_distrib, smul_sub, ← avgGrad_def, ← avgGrad_def, sub_add_cancel]
  · filter_upwards [hvar_ce] with ω hω
    rw [hω, smul_eq_mul]
    let u : Fin n → EuclideanSpace ℝ ι := fun j ↦ g_comp j (x ω) - g_comp j (w ω)
    let uB : Finset (Fin n) → EuclideanSpace ℝ ι := fun B ↦ (b : ℝ)⁻¹ • ∑ j ∈ B, u j
    let uAvg : EuclideanSpace ℝ ι := (n : ℝ)⁻¹ • ∑ j : Fin n, u j
    have huAvg : (#P : ℝ)⁻¹ • ∑ B ∈ P, uB B = uAvg := powersetCard_avg_eq hb1 hbn u
    have hrew (B : Finset (Fin n)) (hB : B ∈ P) :
        lsvrgBatchGrad g_comp B (x ω) (w ω) - avgGrad g_comp (x ω) = uB B - uAvg := by
      simp only [lsvrgBatchGrad_def, subsampleGrad_def, (Finset.mem_powersetCard.1 hB).2,
        uB, uAvg, u, Finset.sum_sub_distrib, smul_sub, ← avgGrad_def]; abel
    have hvar1 : (#P : ℝ)⁻¹ * ∑ B ∈ P, ‖uB B - uAvg‖ ^ 2 ≤ (#P : ℝ)⁻¹ * ∑ B ∈ P, ‖uB B‖ ^ 2 := by
      let e : Fin (#P) ≃ P := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
      have _ : NeZero (#P) := ⟨hP_pos.ne'⟩
      have h1 := avg_norm_sub_avg_sq_le (fun j : Fin (#P) ↦ uB (e j).1)
      have he1 : ∑ j : Fin (#P), uB (e j).1 = ∑ B ∈ P, uB B := by
        rw [Equiv.sum_comp e (fun B : P ↦ uB B.1), Finset.sum_coe_sort P uB]
      have he2 : ∑ j : Fin (#P), ‖uB (e j).1 - uAvg‖ ^ 2 = ∑ B ∈ P, ‖uB B - uAvg‖ ^ 2 := by
        rw [Equiv.sum_comp e (fun B : P ↦ ‖uB B.1 - uAvg‖ ^ 2),
          Finset.sum_coe_sort P (fun B ↦ ‖uB B - uAvg‖ ^ 2)]
      have he3 : ∑ j : Fin (#P), ‖uB (e j).1‖ ^ 2 = ∑ B ∈ P, ‖uB B‖ ^ 2 := by
        rw [Equiv.sum_comp e (fun B : P ↦ ‖uB B.1‖ ^ 2),
          Finset.sum_coe_sort P (fun B ↦ ‖uB B‖ ^ 2)]
      rwa [he1, huAvg, he2, he3] at h1
    have hjensen (B : Finset (Fin n)) (hB : B ∈ P) :
        ‖uB B‖ ^ 2 ≤ (b : ℝ)⁻¹ * ∑ j ∈ B, ‖u j‖ ^ 2 := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 (by omega)
      rw [show ‖uB B‖ ^ 2 = ((b : ℝ)⁻¹) ^ 2 * ‖∑ j ∈ B, u j‖ ^ 2 by
        simp only [uB, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb_pos.le), mul_pow]]
      have hcs : ‖∑ j ∈ B, u j‖ ^ 2 ≤ (b : ℝ) * ∑ j ∈ B, ‖u j‖ ^ 2 := by
        have h1 := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le B u) 2).trans
          (sq_sum_le_card_mul_sum_sq (s := B) (f := fun j ↦ ‖u j‖))
        rwa [(Finset.mem_powersetCard.1 hB).2] at h1
      exact (mul_le_mul_of_nonneg_left hcs (sq_nonneg _)).trans_eq (by field_simp [hb_pos.ne'])
    have havg2 : (#P : ℝ)⁻¹ * ∑ B ∈ P, (b : ℝ)⁻¹ * ∑ j ∈ B, ‖u j‖ ^ 2 =
        (n : ℝ)⁻¹ * ∑ j : Fin n, ‖u j‖ ^ 2 := by
      simpa only [smul_eq_mul] using powersetCard_avg_eq hb1 hbn (fun j : Fin n ↦ ‖u j‖ ^ 2)
    rw [Finset.sum_congr rfl fun B hB ↦ by rw [hrew B hB]]
    exact hvar1.trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum hjensen)
      (inv_nonneg.2 (Nat.cast_nonneg _))).trans (havg2.trans_le
      (avg_norm_grad_diff_sq_le hL hf_conv hf_smooth hh_prop hh_conv hmin (hx_top ω) (hw_top ω))))

omit [Fintype ι] in
private lemma integrable_comp_finset {α E : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] (P : Finset α) {ℬ : Ω → α}
    (hℬ : Measurable ℬ) (hmem : ∀ ω, ℬ ω ∈ P) (g : α → Ω → E)
    (hg : ∀ B ∈ P, Integrable (g B) μP) :
    Integrable (fun ω ↦ g (ℬ ω) ω) μP := by
  classical
  have hdecomp : (fun ω ↦ g (ℬ ω) ω) =
      fun ω ↦ ∑ B ∈ P, (ℬ ⁻¹' ({B} : Set α)).indicator (g B) ω := by
    ext ω
    rw [Finset.sum_eq_single (ℬ ω)]
    · simp
    · intro B _ hne; simp [hne.symm]
    · intro h; exact absurd (hmem ω) h
  rw [hdecomp]
  exact integrable_finsetSum P fun B hB ↦ (hg B hB).indicator (hℬ (measurableSet_singleton B))

/-- Packages the mini-batch L-SVRG variance bound (`\eqref{s5}`) and Bernoulli reference-point
refresh into `HasVarianceReducedGrad` with constants `a = b = 4 L` and `c = γ = p`. -/
theorem lsvrgBatch_hasVarianceReducedGrad [IsProbabilityMeasure μP] [NeZero n]
    {ℱ : Filtration ℕ mΩ} {L p : ℝ} (hL : 0 < L) (hp0 : 0 < p) (hp1 : p ≤ 1)
    {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f_comp i))
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad L (f_comp i) (g_comp i))
    {h : EuclideanSpace ℝ ι → EReal} (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    {xStar : EuclideanSpace ℝ ι}
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {x w : ℕ → Ω → EuclideanSpace ℝ ι}
    {ℬ : ℕ → Ω → Finset (Fin n)} {refresh : ℕ → Ω → Bool}
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw_meas : ∀ k, StronglyMeasurable[ℱ k] (w k))
    (hx_top : ∀ k ω, h (x k ω) ≠ ⊤) (hw₀_top : ∀ ω, h (w 0 ω) ≠ ⊤)
    (hx_int : ∀ k, Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x k ω)).toReal) μP)
    (hw₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w 0 ω)).toReal) μP)
    (hℬ_meas : ∀ k, Measurable (ℬ k))
    (hℬ_ind : ∀ k, Indep (MeasurableSpace.comap (ℬ k) inferInstance) (ℱ k) μP)
    (hℬ_mem : ∀ k ω, ℬ k ω ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)))
    (hℬ_unif : ∀ k, ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
      μP (ℬ k ⁻¹' {B}) = (Nat.choose n b : ENNReal)⁻¹)
    (href_meas : ∀ k, Measurable (refresh k))
    (href_ind : ∀ k, Indep (MeasurableSpace.comap (refresh k) inferInstance) (ℱ k) μP)
    (href_prob : ∀ k, μP (refresh k ⁻¹' {true}) = ENNReal.ofReal p)
    (hw_step : ∀ k ω, w (k + 1) ω = if refresh k ω then x k ω else w k ω) :
    HasVarianceReducedGrad μP ℱ (avgObj f_comp) (avgGrad g_comp) h xStar x
      (fun k ω ↦ lsvrgBatchGrad g_comp (ℬ k ω) (x k ω) (w k ω))
      (fun k ω ↦ (compositeObj (avgObj f_comp) h (w k ω)).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal)
      (4 * L) (4 * L) p p := by
  have hf_cont : Continuous (avgObj f_comp) :=
    continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_of_hasLipschitzGrad hL (hf_smooth j)).1)
  have hw_top : ∀ k ω, h (w k ω) ≠ ⊤ := fun k ↦ by
    induction k with
    | zero => exact hw₀_top
    | succ k ih =>
      intro ω
      rw [hw_step k ω]
      split_ifs
      exacts [hx_top k ω, ih ω]
  have hw_int : ∀ k, Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (w k ω)).toReal) μP :=
    fun k ↦ by
      induction k with
      | zero => exact hw₀_int
      | succ k ih =>
        refine ((hx_int k).norm.add ih.norm).mono'
          ((stronglyMeasurable_compositeObj_toReal hf_cont hh_prop hh_lsc (hw_meas (k + 1))).mono
            (ℱ.le (k + 1))).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
        rw [hw_step k ω]
        dsimp only [Pi.add_apply]
        split_ifs <;> linarith [norm_nonneg
          (compositeObj (avgObj f_comp) h (x k ω)).toReal, norm_nonneg
          (compositeObj (avgObj f_comp) h (w k ω)).toReal]
  have hFx_m (k : ℕ) : StronglyMeasurable[ℱ k]
      (fun ω ↦ (compositeObj (avgObj f_comp) h (x k ω)).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal) :=
    (stronglyMeasurable_compositeObj_toReal hf_cont hh_prop hh_lsc (hx_meas k)).sub
      stronglyMeasurable_const
  have hξ_m (k : ℕ) : StronglyMeasurable[ℱ k]
      (fun ω ↦ (compositeObj (avgObj f_comp) h (w k ω)).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal) :=
    (stronglyMeasurable_compositeObj_toReal hf_cont hh_prop hh_lsc (hw_meas k)).sub
      stronglyMeasurable_const
  have hlem (k : ℕ) := lsvrgBatch_unbiased_and_variance_bound (ℱ.le k) hL hb1 hbn hf_conv
    hf_smooth hh_prop hh_conv hmin (hx_meas k) (hw_meas k) (hx_top k) (hw_top k) (hx_int k)
    (hw_int k) (hℬ_meas k) (hℬ_ind k) (hℬ_mem k) (hℬ_unif k)
  refine hasVarianceReducedGrad_iff.2 ⟨by positivity, by positivity, hp0.le, hp0, hp1,
    fun k ω ↦ compositeObj_toReal_sub_nonneg hh_prop hmin (hw_top k ω),
    fun k ↦ ⟨hx_meas k, hξ_m k⟩, fun k ↦ ?_, fun k ↦ (hlem k).1,
    fun k ↦ by filter_upwards [(hlem k).2] with ω hω; linarith, fun k ↦ ?_⟩
  · set P := Finset.powersetCard b (Finset.univ : Finset (Fin n))
    have hx_i := integrable_comp_grads_of_compositeObj hL hf_conv hf_smooth hh_prop hh_conv hmin
      (ℱ.le k) (hx_meas k) (hx_top k) (hx_int k)
    have hw_i := integrable_comp_grads_of_compositeObj hL hf_conv hf_smooth hh_prop hh_conv hmin
      (ℱ.le k) (hw_meas k) (hw_top k) (hw_int k)
    have hx_avg : Integrable (fun ω ↦ avgGrad g_comp (x k ω)) μP := by
      simpa only [subsampleGrad_univ] using hx_i.2.2 Finset.univ
    have hw_avg : Integrable (fun ω ↦ avgGrad g_comp (w k ω)) μP := by
      simpa only [subsampleGrad_univ] using hw_i.2.2 Finset.univ
    refine ⟨integrable_comp_finset P (hℬ_meas k) (hℬ_mem k)
        (fun B ω ↦ lsvrgBatchGrad g_comp B (x k ω) (w k ω))
        fun B _ ↦ ((hx_i.2.2 B).sub (hw_i.2.2 B)).add hw_avg,
      hx_avg,
      integrable_comp_finset P (hℬ_meas k) (hℬ_mem k)
        (fun B ω ↦ ‖lsvrgBatchGrad g_comp B (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ^ 2)
        fun B _ ↦ integrable_lsvrgBatch_err_sq hL hf_conv hf_smooth hh_prop hh_conv hmin
          (ℱ.le k) (hx_meas k) (hw_meas k) (hx_top k) (hw_top k) (hx_int k) (hw_int k) B,
      (hw_int k).sub (integrable_const _), hx_int k⟩
  · have hrew : (fun ω ↦ (compositeObj (avgObj f_comp) h (w (k + 1) ω)).toReal -
        (compositeObj (avgObj f_comp) h xStar).toReal) =
      fun ω ↦ if refresh k ω then (compositeObj (avgObj f_comp) h (x k ω)).toReal -
          (compositeObj (avgObj f_comp) h xStar).toReal
        else (compositeObj (avgObj f_comp) h (w k ω)).toReal -
          (compositeObj (avgObj f_comp) h xStar).toReal :=
      funext fun ω ↦ by rw [hw_step k ω]; split_ifs <;> rfl
    rw [hrew]
    filter_upwards [condExp_indep_bernoulli (ℱ.le k) (href_meas k) (href_ind k) hp0.le
      (href_prob k) (hFx_m k) (hξ_m k) ((hx_int k).sub (integrable_const _))
      ((hw_int k).sub (integrable_const _))] with ω hω
    linarith

end LsvrgVariance

end Papers.arxiv_2409_16971
