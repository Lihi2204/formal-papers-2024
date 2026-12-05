module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elissa Mhanna, Mohamad Assaad, "Rendering
   Wireless Environments Useful for Gradient Estimators: A Zero-Order Stochastic Federated
   Learning Method", arXiv:2401.17460 (v3), https://arxiv.org/abs/2401.17460. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17460.EstimatorBias
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Independence.InfinitePi

/-!
# Upper Bound on the Gradient Estimator Bias Norm (Lemma 4)

This module formalizes Lemma 4 (`\label{bias-norm-lemma}`, Appendix B.3 `\label{bias-norm}`)
of `arXiv:2401.17460v3`, showing that under Assumptions 1–4 the conditional bias
vector $b_k$ satisfies $\|b_k\| \le c_3^{\sharp} |\gamma_k|$ almost surely with
$c_3^{\sharp} > 0$ (`sharpBiasNormConst`). It also provides a canonical 1-device 1-dimensional
Gaussian-channel / Rademacher-perturbation ZOFL system (`exists_oneDevice_zofl_system`) and records
the genuine-system counterexample `appendix_b3_eq10_counterexample` showing why the $1/\sigma_h^4$
factor omitted in the printed constant of Appendix B.3 eq. `(10)` (`\label{bias_norm}`,
`biasNormConst`) is needed when $\sigma_h < 1$.

## Main results

* `Papers.arxiv_2401_17460.sharpBiasNormConst_pos`: strict positivity $c_3^{\sharp} > 0$
  for $N \ge 1$.
* `Papers.arxiv_2401_17460.sharpBiasNormConst_nonneg`: nonnegativity $c_3^{\sharp} \ge 0$
  for all $N \in \mathbb{N}$.
* `Papers.arxiv_2401_17460.estimatorBias_norm_le_ae`: almost-sure bound
  $\|b_k\| \le c_3^{\sharp} |\gamma_k|$ (Lemma 4 / Appendix B.3).
* `Papers.arxiv_2401_17460.exists_biasNormConst`: existential form
  $\exists c_3 > 0,\ \|b_k\| \le c_3 \gamma_k$ a.s. matching Lemma 4 in Section III.
* `Papers.arxiv_2401_17460.exists_oneDevice_zofl_system`: canonical 1-device 1-dimensional
  Gaussian-channel ZOFL system builder for smooth bounded scalar losses.
* `Papers.arxiv_2401_17460.appendix_b3_eq10_counterexample`: genuine-system counterexample
  for the omitted $1/\sigma_h^4$ factor in Appendix B.3 eq. `(10)`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real InnerProductSpace

namespace Papers.arxiv_2401_17460

section BiasNormBound

variable {N d : ℕ} {S Ω : Type*} [MeasurableSpace S] {mΩ : MeasurableSpace Ω}

private abbrev BiasDomInnovation (N d : ℕ) (S : Type*) : Type _ :=
  (Fin N → ℝ × ℝ) × (Fin N → ℝ × ℝ) × EuclideanSpace ℝ (Fin d) × (Fin N → S)

private noncomputable def biasDomRV
    (h n : Fin N → ℕ → Ω → ℝ) (sData : Fin N → ℕ → Ω → S)
    (Φ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    BiasDomInnovation N d S :=
  (fun i ↦ (h i (2 * k) ω, h i (2 * k + 1) ω),
    fun i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω),
    Φ k ω,
    fun i ↦ sData i (2 * k + 1) ω)

private noncomputable def biasDomKernel (preConst σ_h : ℝ)
    (_u : Unit) (y : BiasDomInnovation N d S) : ℝ :=
  preConst * ∑ i : Fin N, (|(y.1 i).2| *
    ∑ j : Fin N, ((y.1 j).1 ^ 2 / σ_h ^ 4 + (y.2.1 j).1 ^ 2))

private lemma stronglyMeasurable_biasDomKernel (preConst σ_h : ℝ) :
    StronglyMeasurable
      (Function.uncurry (biasDomKernel (N := N) (d := d) (S := S) preConst σ_h)) := by
  have hm : Measurable (fun q : Unit × BiasDomInnovation N d S ↦
      preConst * ∑ i : Fin N, (|(q.2.1 i).2| *
        ∑ j : Fin N, ((q.2.1 j).1 ^ 2 / σ_h ^ 4 + (q.2.2.1 j).1 ^ 2))) := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hh2 : Measurable (fun q : Unit × BiasDomInnovation N d S ↦ |(q.2.1 i).2|) :=
      continuous_abs.measurable.comp
        (measurable_snd.comp ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)))
    have hinner : Measurable (fun q : Unit × BiasDomInnovation N d S ↦
        ∑ j : Fin N, ((q.2.1 j).1 ^ 2 / σ_h ^ 4 + (q.2.2.1 j).1 ^ 2)) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        (((measurable_fst.comp
          ((measurable_pi_apply j).comp
            (measurable_fst.comp measurable_snd))).pow_const 2).div_const _).add
          ((measurable_fst.comp
            ((measurable_pi_apply j).comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd)))).pow_const 2)
    exact hh2.mul hinner
  exact hm.stronglyMeasurable

/-- Strict positivity of the sharp bias-norm proportionality constant `sharpBiasNormConst`
when $N \ge 1$. -/
lemma sharpBiasNormConst_pos [NeZero N] {β₁ β₂ β₃ K_hh σ_h σ_n : ℝ}
    (hσ_pos : 0 < σ_h) (hK_pos : 0 < K_hh) (hβ₁_pos : 0 < β₁)
    (hβ₂_pos : 0 < β₂) (hβ₃_pos : 0 < β₃) :
    0 < sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n := by
  rw [sharpBiasNormConst_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (NeZero.pos N)
  have hpi_pos : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_nn : 0 ≤ Real.sqrt (σ_h ^ 4 - K_hh ^ 2) := Real.sqrt_nonneg _
  have hterm1 : 0 < (2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h := by
    have : 0 < 2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2) := by linarith
    positivity
  have hterm2 : 0 ≤ ((N : ℝ) - 1) * σ_h := mul_nonneg (by linarith) hσ_pos.le
  have hterm3 : 0 ≤ (N : ℝ) * σ_h ^ 3 * σ_n ^ 2 := by positivity
  have hbracket : 0 < (2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h +
      ((N : ℝ) - 1) * σ_h + (N : ℝ) * σ_h ^ 3 * σ_n ^ 2 := by linarith
  have hpref : 0 < 2 * (N : ℝ) ^ 2 * β₃ * β₂ ^ 3 / (β₁ * K_hh) := by positivity
  exact mul_pos (mul_pos hpref hpi_pos) hbracket

/-- Nonnegativity of `sharpBiasNormConst` for every $N \in \mathbb{N}$ (including $N = 0$). -/
lemma sharpBiasNormConst_nonneg {β₁ β₂ β₃ K_hh σ_h σ_n : ℝ}
    (hσ_pos : 0 < σ_h) (hK_pos : 0 < K_hh) (hβ₁_pos : 0 < β₁)
    (hβ₂_pos : 0 < β₂) (hβ₃_pos : 0 < β₃) :
    0 ≤ sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [sharpBiasNormConst_def]
  · have : NeZero N := ⟨hN.ne'⟩
    exact (sharpBiasNormConst_pos (N := N) hσ_pos hK_pos hβ₁_pos hβ₂_pos hβ₃_pos).le

/-- **Lemma 4 (`\label{bias-norm-lemma}`, Appendix B.3 `\label{bias_norm}` eq. `(10)`)**:
Under Assumptions 1–4, the conditional bias vector $b_k$ satisfies
$\|b_k\| \le c_3^{\sharp} |\gamma_k|$ almost surely. -/
theorem estimatorBias_norm_le_ae {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) (k : ℕ)
    (hγ : γ k ≠ 0) :
    ∀ᵐ ω ∂P, ‖estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω‖ ≤
      sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n * |γ k| := by
  have hσ_pos : 0 < σ_h := hchan.1
  have hK_pos : 0 < K_hh := hchan.2.1
  have hβ₁_pos : 0 < β₁ := hpert.1
  have hβ₂_pos : 0 < β₂ := hpert.2.1
  have hβ₃_pos : 0 < β₃ := hsmooth.1
  have hadapt := zoflIterate_stronglyAdapted hloss hind hiter
  let preConst : ℝ := (β₃ / (2 * σ_h ^ 2)) * γ k ^ 2 * β₂ ^ 3 * (2 * (N : ℝ))
  have hpre_nn : 0 ≤ preConst := by dsimp only [preConst]; positivity
  let remVec : Ω → EuclideanSpace ℝ (Fin d) := fun ω' ↦
    (∑ i : Fin N, h i (2 * k + 1) ω' * taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω') • Φ k ω'
  let domScalar : Ω → ℝ := fun ω' ↦
    preConst * ∑ i : Fin N, (|h i (2 * k + 1) ω'| *
      ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2))
  have hrem_int : Integrable remVec P := by
    have heq : remVec = fun ω' ↦ ∑ i : Fin N,
        (h i (2 * k + 1) ω' * taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω') • Φ k ω' :=
      funext fun _ ↦ Finset.sum_smul
    rw [heq]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_taylorRemainder_term hnoise hpert hsmooth hchan hind i k
        ((hadapt.1 k).mono (ℱ.le k)).measurable
  have hdom_int : Integrable domScalar P :=
    (integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_and_integral_biasDom hnoise hchan hind i k).1).const_mul preConst
  have hpw_le : ∀ ω', ‖remVec ω'‖ ≤ domScalar ω' := by
    intro ω'
    have heq : remVec ω' = ∑ i : Fin N,
        (h i (2 * k + 1) ω' * taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω') • Φ k ω' :=
      Finset.sum_smul
    rw [heq]
    calc
      ‖∑ i : Fin N, (h i (2 * k + 1) ω' *
            taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω') • Φ k ω'‖
        ≤ ∑ i : Fin N, ‖(h i (2 * k + 1) ω' *
            taylorRemainder Fᵢ σ_h γ h n Φ θ i k ω') • Φ k ω'‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i : Fin N, preConst * (|h i (2 * k + 1) ω'| *
            ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦
            taylorRemainder_term_norm_le hpert hsmooth hchan γ n θ i k ω'
      _ = domScalar ω' := by
          dsimp only [domScalar]
          rw [← Finset.mul_sum]
  have hRV_meas : Measurable (biasDomRV h n sData Φ k) :=
    (measurable_pi_iff.mpr fun i ↦ (hchan.2.2.2.1 i _).prodMk (hchan.2.2.2.1 i _)).prodMk
      ((measurable_pi_iff.mpr fun i ↦ (hnoise.2.1 i _).prodMk (hnoise.2.1 i _)).prodMk
        ((hpert.2.2.1 k).prodMk (measurable_pi_iff.mpr fun i ↦ hind.2.1 i _)))
  have hce_dom : P[domScalar | ℱ k] =ᵐ[P] fun _ ↦ ∫ ω', domScalar ω' ∂P := by
    have hdis := condExp_comp_of_indep
      (MeasurableSpace.comap (biasDomRV h n sData Φ k) inferInstance) (ℱ k)
      hRV_meas.comap_le (ℱ.le k) (hind.2.2.2.2.2.2.2.2.2.1 k)
      (φ := biasDomKernel (N := N) (d := d) (S := S) preConst σ_h)
      (@measurable_const Unit Ω _ (ℱ k) ()) (comap_measurable (biasDomRV h n sData Φ k))
      (stronglyMeasurable_biasDomKernel preConst σ_h) hdom_int
    filter_upwards [hdis] with ω hω
    have hmap : ∫ y, biasDomKernel preConst σ_h () y
          ∂(Measure.map (biasDomRV h n sData Φ k) P) =
        ∫ ω', domScalar ω' ∂P :=
      integral_map hRV_meas.aemeasurable
        ((stronglyMeasurable_biasDomKernel (S := S) preConst σ_h).comp_measurable
          (measurable_prodMk_left (x := ()))).aestronglyMeasurable
    exact hω.trans hmap
  have hnorm_ce := norm_condExp_le (μ := P) (m := ℱ k) remVec
  have hmono_ce := condExp_mono (μ := P) (m := ℱ k) hrem_int.norm hdom_int
    (ae_of_all P hpw_le)
  have hint_dom_le : ∫ ω', domScalar ω' ∂P ≤
      preConst * ((N : ℝ) * (Real.sqrt (2 / Real.pi) *
        ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3 +
          ((N : ℝ) - 1) / σ_h + (N : ℝ) * σ_h * σ_n ^ 2))) := by
    dsimp only [domScalar]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      (integrable_and_integral_biasDom hnoise hchan hind i k).1]
    refine mul_le_mul_of_nonneg_left ?_ hpre_nn
    calc
      ∑ i : Fin N, ∫ ω', |h i (2 * k + 1) ω'| *
            ∑ j : Fin N, (h j (2 * k) ω' ^ 2 / σ_h ^ 4 + n j (2 * k) ω' ^ 2) ∂P
        ≤ ∑ _i : Fin N, Real.sqrt (2 / Real.pi) *
              ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3 +
                ((N : ℝ) - 1) / σ_h + (N : ℝ) * σ_h * σ_n ^ 2) :=
          Finset.sum_le_sum fun i _ ↦
            (integrable_and_integral_biasDom hnoise hchan hind i k).2
      _ = (N : ℝ) * (Real.sqrt (2 / Real.pi) *
              ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3 +
                ((N : ℝ) - 1) / σ_h + (N : ℝ) * σ_h * σ_n ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  filter_upwards [hnorm_ce, hmono_ce, hce_dom] with ω h1 h2 h3
  rw [estimatorBias_def, norm_smul, Real.norm_eq_abs]
  have hrem_bound : ‖(P[remVec | ℱ k]) ω‖ ≤
      preConst * ((N : ℝ) * (Real.sqrt (2 / Real.pi) *
        ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3 +
          ((N : ℝ) - 1) / σ_h + (N : ℝ) * σ_h * σ_n ^ 2))) :=
    (h1.trans h2).trans ((le_of_eq h3).trans hint_dom_le)
  have hscale_abs : |σ_h ^ 4 / (β₁ * K_hh * γ k)| = σ_h ^ 4 / (β₁ * K_hh * |γ k|) := by
    rw [abs_div, abs_of_pos (pow_pos hσ_pos 4), abs_mul, abs_mul,
      abs_of_pos hβ₁_pos, abs_of_pos hK_pos]
  rw [hscale_abs]
  by_cases hN0 : N = 0
  · subst hN0
    simp [sharpBiasNormConst_def]
  · have hN_ge : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hN0)
    have h1 : 0 ≤ (2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3 := by positivity
    have h2 : 0 ≤ ((N : ℝ) - 1) / σ_h := div_nonneg (by linarith) hσ_pos.le
    have h3 : 0 ≤ (N : ℝ) * σ_h * σ_n ^ 2 := by positivity
    have hbracket_nn : 0 ≤ Real.sqrt (2 / Real.pi) *
        ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3 +
          ((N : ℝ) - 1) / σ_h + (N : ℝ) * σ_h * σ_n ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    calc
      (σ_h ^ 4 / (β₁ * K_hh * |γ k|)) * ‖(P[remVec | ℱ k]) ω‖
        ≤ (σ_h ^ 4 / (β₁ * K_hh * |γ k|)) *
            (preConst * ((N : ℝ) * (Real.sqrt (2 / Real.pi) *
              ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3 +
                ((N : ℝ) - 1) / σ_h + (N : ℝ) * σ_h * σ_n ^ 2)))) :=
          mul_le_mul_of_nonneg_left hrem_bound (by positivity)
      _ = 1 * (N : ℝ) ^ 2 * β₃ * β₂ ^ 3 * σ_h ^ 2 / (β₁ * K_hh) *
            (Real.sqrt (2 / Real.pi) *
              ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3 +
                ((N : ℝ) - 1) / σ_h + (N : ℝ) * σ_h * σ_n ^ 2)) * |γ k| := by
          dsimp only [preConst]
          have hγ_abs_ne : |γ k| ≠ 0 := abs_ne_zero.mpr hγ
          have hsq_abs : γ k ^ 2 = |γ k| ^ 2 := (sq_abs _).symm
          rw [hsq_abs]
          field_simp [hσ_pos.ne', hβ₁_pos.ne', hK_pos.ne', hγ_abs_ne]
      _ ≤ 2 * (N : ℝ) ^ 2 * β₃ * β₂ ^ 3 * σ_h ^ 2 / (β₁ * K_hh) *
            (Real.sqrt (2 / Real.pi) *
              ((2 * K_hh + Real.sqrt (σ_h ^ 4 - K_hh ^ 2)) / σ_h ^ 3 +
                ((N : ℝ) - 1) / σ_h + (N : ℝ) * σ_h * σ_n ^ 2)) * |γ k| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          refine mul_le_mul_of_nonneg_right ?_ hbracket_nn
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hfactor : 0 ≤ (N : ℝ) ^ 2 * β₃ * β₂ ^ 3 * σ_h ^ 2 := by positivity
          nlinarith
      _ = sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n * |γ k| := by
          rw [sharpBiasNormConst_def]
          field_simp [hσ_pos.ne']

/-- **Lemma 4 (`\label{bias-norm-lemma}`, Section III)**:
Existential form matching Section III of `arXiv:2401.17460v3`: for $N \ge 1$, there exists
$c_3 > 0$ such that $\|b_k\| \le c_3 \gamma_k$ almost surely whenever $\gamma_k > 0$. -/
theorem exists_biasNormConst [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → S → ℝ} {D : Fin N → Measure S}
    {Fᵢ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {θStar : EuclideanSpace ℝ (Fin d)}
    {C σ_h K_hh σ_n β₁ β₂ β₃ : ℝ}
    {α γ : ℕ → ℝ} {h n : Fin N → ℕ → Ω → ℝ} {sData : Fin N → ℕ → Ω → S}
    {Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {θInit : Ω → EuclideanSpace ℝ (Fin d)}
    (hnoise : NoiseAssumption P n σ_n)
    (hpert : PerturbationAssumption P Φ β₁ β₂)
    (hloss : LocalLossAssumption f D Fᵢ C)
    (hsmooth : ObjectiveSmoothnessAssumption Fᵢ F θStar β₃)
    (hchan : ChannelModelAssumption P h σ_h K_hh)
    (hind : RoundIndependenceAssumption P ℱ D h n sData Φ θInit)
    (hiter : IsZoflIterate f σ_h α γ h n sData Φ θInit θ) :
    ∃ c₃ > 0, ∀ k : ℕ, 0 < γ k →
      ∀ᵐ ω ∂P, ‖estimatorBias P ℱ Fᵢ β₁ K_hh σ_h γ h n Φ θ k ω‖ ≤ c₃ * γ k := by
  refine ⟨sharpBiasNormConst N β₁ β₂ β₃ K_hh σ_h σ_n,
    sharpBiasNormConst_pos hchan.1 hchan.2.1 hpert.1 hpert.2.1 hsmooth.1, ?_⟩
  intro k hγ_pos
  filter_upwards [estimatorBias_norm_le_ae hnoise hpert hloss hsmooth hchan hind hiter k
    hγ_pos.ne'] with ω hω
  rwa [abs_of_pos hγ_pos] at hω

private def bool2Measure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_bool2 : IsProbabilityMeasure bool2Measure where
  measure_univ := by
    simp only [bool2Measure, add_apply, smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

private abbrev OneDevOmega : Type := ℕ → ℝ × Bool

private def oneDevSign : Bool → ℝ
  | true => 1
  | false => -1

private lemma iIndepFun_const {ι Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {β : ι → Type*} {mβ : ∀ i, MeasurableSpace (β i)}
    (c : ∀ i, β i) : iIndepFun (fun i (_ : Ω) ↦ c i) P := by
  rw [iIndepFun_iff]
  intro s f' hf'
  have hconst : ∀ i ∈ s, f' i = ∅ ∨ f' i = Set.univ := by
    intro i hi
    obtain ⟨u, _, hfu⟩ := hf' i hi
    by_cases hu : c i ∈ u
    · right; ext ω; simp [← hfu, hu]
    · left; ext ω; simp [← hfu, hu]
  by_cases hem : ∃ i ∈ s, f' i = ∅
  · obtain ⟨i, hi, hfi⟩ := hem
    have hinter : (⋂ j ∈ s, f' j) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
      exact ⟨i, hi, by simp [hfi]⟩
    rw [hinter, measure_empty, Finset.prod_eq_zero hi (by simp [hfi])]
  · have huniv : ∀ i ∈ s, f' i = Set.univ := fun i hi ↦
      (hconst i hi).resolve_left fun h0 ↦ hem ⟨i, hi, h0⟩
    have hinter : (⋂ j ∈ s, f' j) = Set.univ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_univ, iff_true]
      intro i hi; rw [huniv i hi]; trivial
    rw [hinter, measure_univ, Finset.prod_eq_one fun i hi ↦ by rw [huniv i hi, measure_univ]]

private lemma measurable_toEuclidean1 :
    Measurable ((WithLp.equiv 2 (Fin 1 → ℝ)).symm :
      (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) := by
  have heq : ((WithLp.equiv 2 (Fin 1 → ℝ)).symm :
      (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) =
      fun x ↦ x 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i
    fin_cases i
    simp [EuclideanSpace.single]
  rw [heq]
  exact ((continuous_apply 0).smul continuous_const).measurable

/-- Canonical 1-device 1-dimensional Gaussian-channel / Rademacher-perturbation / zero-noise
1P-ZOFL system instantiated from a scalar $C^2$ bounded objective $\varphi : \mathbb{R} \to
\mathbb{R}$ attaining its minimum at $\theta^*$. Used to exhibit genuine-system counterexamples to
constant and exponent errors in the paper's appendices. -/
theorem exists_oneDevice_zofl_system
    (φ : ℝ → ℝ) (θStarScalar θ₀Scalar C β₃ σ_h β₂ α₀ γ₀ : ℝ) (L_f : ℝ≥0)
    (hC : 0 < C) (hβ₃ : 0 < β₃) (hσ_h : 0 < σ_h) (hβ₂ : 0 < β₂)
    (hα₀ : 0 < α₀) (hγ₀ : 0 < γ₀)
    (hφ_bdd : ∀ x, |φ x| ≤ C) (hφ_lip : LipschitzWith L_f φ) (hφ_c2 : ContDiff ℝ 2 φ)
    (hφ_d2 : ∀ x, |deriv (deriv φ) x| ≤ β₃) (hφ_min : ∀ x, φ θStarScalar ≤ φ x) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ)
      (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ) (D : Fin 1 → Measure Unit)
      (Fᵢ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ) (θStar : EuclideanSpace ℝ (Fin 1))
      (α γ : ℕ → ℝ) (h n : Fin 1 → ℕ → Ω → ℝ) (sData : Fin 1 → ℕ → Ω → Unit)
      (Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (θInit : Ω → EuclideanSpace ℝ (Fin 1)),
      NoiseAssumption P n 0 ∧
      PerturbationAssumption P Φ (β₂ ^ 2) β₂ ∧
      LocalLossAssumption f D Fᵢ C ∧
      ObjectiveSmoothnessAssumption Fᵢ F θStar β₃ ∧
      StepSizeAssumption α γ ∧
      ChannelModelAssumption P h σ_h (σ_h ^ 2) ∧
      RoundIndependenceAssumption P ℱ D h n sData Φ θInit ∧
      IsZoflIterate f σ_h α γ h n sData Φ θInit θ ∧
      ℱ 0 = ⊥ ∧
      (α 0 = α₀ ∧ γ 0 = γ₀) ∧
      (∀ i θ_val, Fᵢ i θ_val = φ (θ_val 0)) ∧
      (∀ θ_val, F θ_val = φ (θ_val 0)) ∧
      (∀ ω, θ 0 ω 0 = θ₀Scalar) ∧
      suboptimalityGap F θ θStar 0 = (fun _ ↦ φ θ₀Scalar - φ θStarScalar) ∧
      gradient F ((WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ θ₀Scalar)) =
        (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ deriv φ θ₀Scalar) ∧
      (∀ ω, h 0 1 ω = h 0 0 ω ∧ n 0 0 ω = 0 ∧ n 0 1 ω = 0) ∧
      (∀ (G : ℝ → ℝ → ℝ),
        Measurable (fun x : ℝ ↦ G x β₂) →
        Measurable (fun x : ℝ ↦ G x (-β₂)) →
        Integrable (fun x : ℝ ↦ G x β₂) (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) →
        Integrable (fun x : ℝ ↦ G x (-β₂)) (gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) →
        ∫ ω, G (h 0 0 ω) (Φ 0 ω 0) ∂P =
          (1 / 2 : ℝ) * (∫ x, G x β₂ ∂gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩) +
          (1 / 2 : ℝ) * (∫ x, G x (-β₂) ∂gaussianReal 0 ⟨σ_h ^ 2, sq_nonneg σ_h⟩)) ∧
      (∀ a b : ℝ, a < b →
        0 < P.real {ω | h 0 0 ω ∈ Set.Icc a b ∧ Φ 0 ω 0 = -β₂}) := by
  let v : ℝ≥0 := ⟨σ_h ^ 2, sq_nonneg σ_h⟩
  let ν : Measure ℝ := gaussianReal 0 v
  have : IsProbabilityMeasure bool2Measure := isProbabilityMeasure_bool2
  let P : Measure OneDevOmega := Measure.infinitePi fun _ : ℕ ↦ ν.prod bool2Measure
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun k ↦ ⨆ (m : ℕ) (_ : m < k),
        MeasurableSpace.comap (fun ω : OneDevOmega ↦ ω m) inferInstance
      mono' := fun i j hij ↦ iSup₂_mono' fun m hm ↦ ⟨m, lt_of_lt_of_le hm hij, le_rfl⟩
      le' := fun k ↦ iSup₂_le fun m _ ↦ (measurable_pi_apply m).comap_le }
  let Fᵢ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ θ_val ↦ φ (θ_val 0)
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := globalObjective Fᵢ
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ := fun _ θ_val _ ↦ φ (θ_val 0)
  let D : Fin 1 → Measure Unit := fun _ ↦ Measure.dirac ()
  let θStar : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ θStarScalar
  let α : ℕ → ℝ := fun k ↦ α₀ * (1 + (k : ℝ)) ^ (-(3 / 4 : ℝ))
  let γ : ℕ → ℝ := fun k ↦ γ₀ * (1 + (k : ℝ)) ^ (-(1 / 8 : ℝ))
  let h : Fin 1 → ℕ → OneDevOmega → ℝ := fun _ t ω ↦ (ω (t / 2)).1
  let n : Fin 1 → ℕ → OneDevOmega → ℝ := fun _ _ _ ↦ 0
  let sData : Fin 1 → ℕ → OneDevOmega → Unit := fun _ _ _ ↦ ()
  let Φ : ℕ → OneDevOmega → EuclideanSpace ℝ (Fin 1) := fun k ω ↦
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ β₂ * oneDevSign (ω k).2
  let θInit : OneDevOmega → EuclideanSpace ℝ (Fin 1) := fun _ ↦
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ θ₀Scalar
  let θ : ℕ → OneDevOmega → EuclideanSpace ℝ (Fin 1) := zoflIterate f σ_h α γ h n sData Φ θInit
  have hmap_k : ∀ k : ℕ, Measure.map (fun ω : OneDevOmega ↦ ω k) P =
      ν.prod bool2Measure := fun k ↦ Measure.infinitePi_map_eval _ k
  have hmap_chan : ∀ k : ℕ, Measure.map (fun ω : OneDevOmega ↦ (ω k).1) P = ν := by
    intro k
    have heq : (fun ω : OneDevOmega ↦ (ω k).1) = Prod.fst ∘ (fun ω : OneDevOmega ↦ ω k) := rfl
    rw [heq, ← Measure.map_map measurable_fst (measurable_pi_apply k), hmap_k k,
      Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_pert : ∀ k : ℕ, Measure.map (fun ω : OneDevOmega ↦ (ω k).2) P = bool2Measure := by
    intro k
    have heq : (fun ω : OneDevOmega ↦ (ω k).2) = Prod.snd ∘ (fun ω : OneDevOmega ↦ ω k) := rfl
    rw [heq, ← Measure.map_map measurable_snd (measurable_pi_apply k), hmap_k k,
      Measure.map_snd_prod, measure_univ, one_smul]
  let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hhasgrad : ∀ x : EuclideanSpace ℝ (Fin 1),
      HasGradientAt (fun θ_val : EuclideanSpace ℝ (Fin 1) ↦ φ (θ_val 0))
        (deriv φ (x 0) • e0) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt,
      show (fun θ_val : EuclideanSpace ℝ (Fin 1) ↦ φ (θ_val 0)) = φ ∘ fun z ↦ z 0 from rfl]
    have hd1 : HasDerivAt φ (deriv φ (x 0)) (x 0) :=
      ((hφ_c2.differentiable (by norm_num)).differentiableAt).hasDerivAt
    have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        proj0.toContinuousLinearMap x := proj0.hasFDerivAt
    have hcomp := hd1.comp_hasFDerivAt x hd2
    convert hcomp using 1
    ext v
    rw [InnerProductSpace.toDual_apply_apply, inner_smul_left]
    simp [e0, proj0, EuclideanSpace.inner_single_left]
  have hgrad_phi : gradient (fun θ_val : EuclideanSpace ℝ (Fin 1) ↦ φ (θ_val 0)) =
      fun x ↦ deriv φ (x 0) • e0 :=
    funext fun x ↦ (hhasgrad x).gradient
  have hF_eq : ∀ θ_val : EuclideanSpace ℝ (Fin 1), F θ_val = φ (θ_val 0) := fun θ_val ↦ by
    simp [F, globalObjective_apply, Fᵢ]
  refine ⟨OneDevOmega, inferInstance, P, inferInstance, ℱ, f, D, Fᵢ, F, θStar, α, γ, h, n,
    sData, Φ, θ, θInit, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    zoflIterate_isZoflIterate f σ_h α γ h n sData Φ θInit,
    ?_, ?_, fun _ _ ↦ rfl, hF_eq, fun _ ↦ rfl, ?_, ?_, fun _ ↦ ⟨rfl, rfl, rfl⟩,
    ?_, ?_⟩
  · -- 1. NoiseAssumption
    refine ⟨le_rfl, fun _ _ ↦ measurable_const, fun _ _ ↦ MemLp.zero,
      fun _ _ ↦ by simp [n], fun _ _ ↦ by simp [n], ?_⟩
    exact iIndepFun_const P fun _ : Fin 1 × ℕ ↦ (0 : ℝ)
  · -- 2. PerturbationAssumption
    have hΦ_meas : ∀ k, Measurable (Φ k) := fun k ↦
      measurable_toEuclidean1.comp
        (measurable_pi_iff.mpr fun _ ↦ (measurable_of_finite oneDevSign).const_mul β₂
          |>.comp (measurable_snd.comp (measurable_pi_apply k)))
    refine ⟨sq_pos_of_pos hβ₂, hβ₂, hΦ_meas, ?_, ?_, ?_⟩
    · intro k ω
      rw [EuclideanSpace.norm_eq]
      have hsq : ‖Φ k ω 0‖ ^ 2 = β₂ ^ 2 := by
        cases h_ev : (ω k).2 <;> simp [Φ, oneDevSign, Real.norm_eq_abs, abs_of_pos hβ₂, h_ev]
      simp only [Fin.sum_univ_one, hsq, Real.sqrt_sq hβ₂.le, le_rfl]
    · intro _ j₁ j₂ hj
      exact absurd (Subsingleton.elim j₁ j₂) hj
    · intro k j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have heq : (fun ω ↦ (Φ k ω 0) ^ 2) = fun _ ↦ β₂ ^ 2 := by
        ext ω
        cases h_ev : (ω k).2 <;> simp [Φ, oneDevSign, h_ev]
      rw [heq, integral_const, probReal_univ, one_smul]
  · -- 3. LocalLossAssumption
    refine ⟨hC, fun _ ↦ inferInstance, fun _ ↦ ?_, fun _ θ_val _ ↦ hφ_bdd (θ_val 0),
      fun _ _ ↦ ?_, fun _ θ_val ↦ by simp [expectedLocalLoss_def, f, D, Fᵢ]⟩
    · exact ((hφ_c2.continuous.comp proj0.continuous).comp continuous_fst).measurable
    · refine ⟨L_f, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
      have h1 : dist (φ (x 0)) (φ (y 0)) ≤ L_f * dist (x 0) (y 0) := hφ_lip.dist_le_mul (x 0) (y 0)
      have h2 : dist (x 0) (y 0) ≤ dist x y := by
        rw [Real.dist_eq, dist_eq_norm]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      exact h1.trans (mul_le_mul_of_nonneg_left h2 L_f.coe_nonneg)
  · -- 4. ObjectiveSmoothnessAssumption
    refine ⟨hβ₃, fun _ ↦ rfl, fun _ ↦ hφ_c2.comp proj0.contDiff, fun i θ_val ↦ ?_,
      fun θ_val _ ↦ ?_⟩
    · have hgrad_Fi : gradient (Fᵢ i) = fun x ↦ deriv φ (x 0) • e0 := hgrad_phi
      have hd_c1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ_c2).2.2
      have hd2 : HasDerivAt (deriv φ) (deriv (deriv φ) (θ_val 0)) (θ_val 0) :=
        ((hd_c1.differentiable (by norm_num)).differentiableAt).hasDerivAt
      have hfderiv2 : fderiv ℝ (gradient (Fᵢ i)) θ_val =
          (deriv (deriv φ) (θ_val 0) • proj0.toContinuousLinearMap).smulRight e0 := by
        rw [hgrad_Fi]
        exact ((hd2.comp_hasFDerivAt θ_val proj0.hasFDerivAt).smul_const e0).fderiv
      rw [hfderiv2]
      refine ContinuousLinearMap.opNorm_le_bound _ hβ₃.le fun v ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
        norm_smul, Real.norm_eq_abs, abs_mul]
      have he0 : ‖e0‖ = 1 := by simp [e0]
      have hv : |v 0| ≤ ‖v‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      rw [he0, mul_one]
      exact mul_le_mul (hφ_d2 (θ_val 0)) hv (abs_nonneg _) hβ₃.le
    · change F θStar ≤ F θ_val
      rw [hF_eq θStar, hF_eq θ_val]
      have hstar0 : θStar 0 = θStarScalar := by simp [θStar]
      rw [hstar0]
      exact hφ_min (θ_val 0)
  · -- 5. StepSizeAssumption
    simpa [α, γ] using powerLaw_stepSizes_valid (α₀ := α₀) (γ₀ := γ₀)
      (υ₁ := 3 / 4) (υ₂ := 1 / 8) hα₀ hγ₀ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · -- 6. ChannelModelAssumption (exact Gaussian channel N(0, σ_h^2))
    have hh_meas : ∀ i t, Measurable (h i t) := fun _ t ↦
      measurable_fst.comp (measurable_pi_apply (t / 2))
    refine ⟨hσ_h, sq_pos_of_pos hσ_h, le_rfl, hh_meas, fun i k ↦ ?_, fun i j _ hij ↦ ?_⟩
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have hdiv0 : (2 * k) / 2 = k := by omega
      have hdiv1 : (2 * k + 1) / 2 = k := by omega
      have hdiag : (fun ω : OneDevOmega ↦ (h 0 (2 * k) ω, h 0 (2 * k + 1) ω)) =
          (fun x : ℝ ↦ (x, x)) ∘ (fun ω : OneDevOmega ↦ (ω k).1) := by
        ext ω <;> simp [h, hdiv0, hdiv1]
      have hm_diag : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
      have hm_fst : Measurable (fun ω : OneDevOmega ↦ (ω k).1) :=
        measurable_fst.comp (measurable_pi_apply k)
      rw [hdiag, ← Measure.map_map hm_diag hm_fst, hmap_chan k, correlatedGaussianLaw_def]
      have hρ : σ_h ^ 2 / σ_h ^ 2 = 1 := div_self (sq_pos_of_pos hσ_h).ne'
      simp only [hρ, one_pow, sub_self, Real.sqrt_zero, one_mul, zero_mul, add_zero]
      have hcomp : (fun p : ℝ × ℝ ↦ (p.1, p.1)) = (fun x : ℝ ↦ (x, x)) ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map hm_diag measurable_fst]
      change Measure.map (fun x : ℝ ↦ (x, x)) ν =
        Measure.map (fun x : ℝ ↦ (x, x)) (Measure.map Prod.fst (ν.prod ν))
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    · exact absurd (Subsingleton.elim i j) hij
  · -- 7. RoundIndependenceAssumption
    have hcoord_ind : iIndep (fun m : ℕ ↦
        MeasurableSpace.comap (fun ω : OneDevOmega ↦ ω m) inferInstance) P :=
      (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν.prod bool2Measure)
        (fun _ : ℕ ↦ measurable_id)).iIndep
    have hcoord_le : ∀ m : ℕ,
        MeasurableSpace.comap (fun ω : OneDevOmega ↦ ω m) inferInstance ≤
          (inferInstance : MeasurableSpace OneDevOmega) :=
      fun m ↦ (measurable_pi_apply m).comap_le
    have hmeas_round : ∀ k (m : ℕ), m ≤ k →
        Measurable[ℱ (k + 1)] (fun ω : OneDevOmega ↦ ω m) := fun k m hm ↦
      (comap_measurable (fun ω : OneDevOmega ↦ ω m)).mono
        (le_iSup₂_of_le m (Nat.lt_succ_of_le hm) le_rfl) le_rfl
    have hdiv0 : ∀ k : ℕ, (2 * k) / 2 = k := fun k ↦ by omega
    have hdiv1 : ∀ k : ℕ, (2 * k + 1) / 2 = k := fun k ↦ by omega
    refine ⟨stronglyMeasurable_const, fun _ _ ↦ measurable_const, fun _ _ ↦ by simp [sData, D],
      fun k i ↦ measurable_fst.comp (by simpa [hdiv0 k] using hmeas_round k k le_rfl),
      fun k i ↦ measurable_fst.comp (by simpa [hdiv1 k] using hmeas_round k k le_rfl),
      fun _ _ ↦ measurable_const,
      fun _ _ ↦ measurable_const,
      fun _ _ ↦ measurable_const,
      fun k ↦ measurable_toEuclidean1.comp
        (@measurable_pi_iff _ _ _ (ℱ (k + 1)) _ _ |>.mpr fun _ ↦
          (measurable_of_finite (fun b ↦ β₂ * oneDevSign b)).comp
            (measurable_snd.comp (hmeas_round k k le_rfl))),
      fun k ↦ ?_, fun k ↦ ?_,
      fun k ↦ by simpa [n] using indepFun_const_left (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ))) _,
      fun k ↦ by simpa [sData] using indepFun_const_right (Φ k) (fun _ : Fin 1 ↦ ()),
      fun k ↦ iIndepFun_const P fun _ : Fin 1 ↦ ()⟩
    · -- Independence of round-k tuple from ℱ k
      have hdisj : Disjoint ({k} : Set ℕ) {m : ℕ | m < k} := by
        rw [Set.disjoint_left]
        intro m hm1 hm2
        simp only [Set.mem_singleton_iff] at hm1
        simp only [Set.mem_ofPred_eq] at hm2
        omega
      have hind_k := indep_iSup_of_disjoint hcoord_le hcoord_ind hdisj
      let m_k := MeasurableSpace.comap (fun ω : OneDevOmega ↦ ω k) inferInstance
      have hm_k_le : m_k ≤ ⨆ m ∈ ({k} : Set ℕ),
          MeasurableSpace.comap (fun ω : OneDevOmega ↦ ω m) inferInstance :=
        le_iSup₂_of_le k rfl le_rfl
      have htuple_meas : Measurable[m_k]
          (fun ω : OneDevOmega ↦
            (fun i ↦ (h i (2 * k) ω, h i (2 * k + 1) ω),
             fun i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω),
             Φ k ω, fun i ↦ sData i (2 * k + 1) ω)) := by
        refine Measurable.prodMk ?_
          (Measurable.prodMk (@measurable_const _ _ _ m_k (fun _ ↦ (0, 0)))
            (Measurable.prodMk ?_ (@measurable_const _ _ _ m_k (fun _ ↦ ()))))
        · refine @measurable_pi_iff _ _ _ m_k _ _ |>.mpr fun _ ↦ Measurable.prodMk ?_ ?_
          · exact measurable_fst.comp
              (by simpa [hdiv0 k] using comap_measurable (fun ω : OneDevOmega ↦ ω k))
          · exact measurable_fst.comp
              (by simpa [hdiv1 k] using comap_measurable (fun ω : OneDevOmega ↦ ω k))
        · exact measurable_toEuclidean1.comp
            (@measurable_pi_iff _ _ _ m_k _ _ |>.mpr fun _ ↦
              (measurable_of_finite (fun b ↦ β₂ * oneDevSign b)).comp
                (measurable_snd.comp (comap_measurable (fun ω : OneDevOmega ↦ ω k))))
      exact indep_of_indep_of_le_left hind_k (htuple_meas.comap_le.trans hm_k_le)
    · -- IndepFun of h_k and (n_k, Φ_k, sData_k)
      have hm_fst : Measurable (fun ω : OneDevOmega ↦ (ω k).1) :=
        measurable_fst.comp (measurable_pi_apply k)
      have hm_snd : Measurable (fun ω : OneDevOmega ↦ (ω k).2) :=
        measurable_snd.comp (measurable_pi_apply k)
      have hind_pair : IndepFun (fun ω : OneDevOmega ↦ (ω k).1)
          (fun ω : OneDevOmega ↦ (ω k).2) P := by
        rw [indepFun_iff_map_prod_eq_prod_map_map hm_fst.aemeasurable hm_snd.aemeasurable]
        have hpair : (fun ω : OneDevOmega ↦ ((ω k).1, (ω k).2)) = fun ω ↦ ω k := rfl
        rw [hpair, hmap_k k, hmap_chan k, hmap_pert k]
      have hg1 : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ (x, x)) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_id.prodMk measurable_id
      have hg2 : Measurable (fun b : Bool ↦
          (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ)),
           (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ β₂ * oneDevSign b,
           fun _ : Fin 1 ↦ ())) := measurable_of_finite _
      have hconv1 : (fun ω i ↦ (h i (2 * k) ω, h i (2 * k + 1) ω)) =
          (fun x : ℝ ↦ fun _ : Fin 1 ↦ (x, x)) ∘ (fun ω : OneDevOmega ↦ (ω k).1) := by
        ext ω i
        · simp [h, hdiv0 k]
        · simp [h, hdiv1 k]
      have hconv2 : (fun ω ↦ (fun i ↦ (n i (2 * k) ω, n i (2 * k + 1) ω),
            Φ k ω, fun i ↦ sData i (2 * k + 1) ω)) =
          (fun b : Bool ↦ (fun _ : Fin 1 ↦ ((0 : ℝ), (0 : ℝ)),
             (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ β₂ * oneDevSign b,
             fun _ : Fin 1 ↦ ())) ∘
            (fun ω : OneDevOmega ↦ (ω k).2) := rfl
      rw [hconv1, hconv2]
      exact hind_pair.comp hg1 hg2
  · -- ℱ 0 = ⊥
    exact le_antisymm (iSup₂_le fun m hm ↦ (Nat.not_lt_zero m hm).elim) bot_le
  · -- α 0 = α₀ ∧ γ 0 = γ₀
    simp [α, γ]
  · -- suboptimalityGap
    have hθ0_init : θ 0 = θInit := (zoflIterate_isZoflIterate f σ_h α γ h n sData Φ θInit).1
    ext ω
    simp [suboptimalityGap_apply, hF_eq, hθ0_init, θInit, θStar]
  · -- gradient F θ₀
    have heq : F = fun θ_val ↦ φ (θ_val 0) := funext hF_eq
    rw [heq, hgrad_phi]
    ext i; fin_cases i
    simp [e0]
  · -- integral formula over (h 0 0, Φ 0 · 0)
    intro G hGm1 hGm2 hGi1 hGi2
    let H : ℝ × Bool → ℝ := fun p ↦ G p.1 (β₂ * oneDevSign p.2)
    have hH_eq : ∀ p : ℝ × Bool,
        H p = if p.2 = true then G p.1 β₂ else G p.1 (-β₂) := by
      rintro ⟨x, b⟩
      cases b <;> simp [H, oneDevSign]
    have hH_meas : Measurable H := by
      have heq : H = fun p : ℝ × Bool ↦ if p.2 = true then G p.1 β₂ else G p.1 (-β₂) :=
        funext hH_eq
      rw [heq]
      exact Measurable.ite (measurable_snd (measurableSet_singleton true))
        (hGm1.comp measurable_fst) (hGm2.comp measurable_fst)
    have hH_int : Integrable H (ν.prod bool2Measure) := by
      rw [integrable_prod_iff hH_meas.aestronglyMeasurable]
      refine ⟨ae_of_all ν fun _ ↦ Integrable.of_finite, ?_⟩
      have heq_norm : (fun x : ℝ ↦ ∫ b : Bool, ‖H (x, b)‖ ∂bool2Measure) =
          fun x : ℝ ↦ (1 / 2 : ℝ) * ‖G x β₂‖ + (1 / 2 : ℝ) * ‖G x (-β₂)‖ := by
        ext x
        rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
        simp [bool2Measure, Measure.real_def, H, oneDevSign]
      rw [heq_norm]
      exact (hGi1.norm.const_mul (1 / 2)).add (hGi2.norm.const_mul (1 / 2))
    have hcomp : ∀ ω : OneDevOmega, G (h 0 0 ω) (Φ 0 ω 0) = H (ω 0) := fun ω ↦ by
      simp [H, h, Φ]
    simp_rw [hcomp]
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hH_meas.aestronglyMeasurable,
      hmap_k 0, integral_prod_symm H hH_int, integral_fintype Integrable.of_finite,
      Fintype.sum_bool]
    simp [bool2Measure, Measure.real_def, H, oneDevSign, ν, v]
  · -- 0 < P.real {ω | h 0 0 ω ∈ Icc a b ∧ Φ 0 ω 0 = -β₂}
    intro a b hab
    have hev : {ω : OneDevOmega | h 0 0 ω ∈ Set.Icc a b ∧ Φ 0 ω 0 = -β₂} =
        (fun ω : OneDevOmega ↦ ω 0) ⁻¹' (Set.Icc a b ×ˢ {false}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
        h, Φ, Nat.zero_div, WithLp.equiv_symm_apply]
      constructor
      · rintro ⟨hh_mem, hφ_eq⟩
        refine ⟨hh_mem, ?_⟩
        cases h2 : (ω 0).2
        · rfl
        · simp [h2, oneDevSign] at hφ_eq; linarith
      · rintro ⟨hh_mem, h2⟩
        exact ⟨hh_mem, by simp [h2, oneDevSign]⟩
    have hm0 : Measurable (fun ω : OneDevOmega ↦ ω 0) := measurable_pi_apply (0 : ℕ)
    rw [hev, Measure.real_def,
      ← Measure.map_apply hm0
        (measurableSet_Icc.prod (measurableSet_singleton false)),
      hmap_k 0, Measure.prod_prod, ENNReal.toReal_mul]
    have h1 : 0 < (ν (Set.Icc a b)).toReal :=
      ENNReal.toReal_pos (gaussianReal_Icc_pos hσ_h hab).ne' (measure_ne_top ν _)
    have h2 : (bool2Measure {false}).toReal = 1 / 2 := by
      simp [bool2Measure]
    rw [h2]
    positivity

/-- **Counterexample to Appendix B.3 eq. `(10)` (`\label{bias_norm}`, `biasNormConst`)**:
Constructs a genuine 1P-ZOFL system with exact Gaussian channel $h_{1,t} \sim \mathcal{N}(0,
\sigma_h^2)$ satisfying every standing assumption (`N = 1, d = 1`, `σ_h = 1/10`, `K_hh = 1/100`,
`σ_n = 0`, `β₁ = β₂ = 1`, `β₃ = 1`, `C = 2`, $f_1(\theta, s) = 1 + \sin(\theta)$, $\theta_0 = 0$,
$\gamma_0 = 1/10$) for which $\|b_0(\omega)\| > c_3 \gamma_0$ almost surely when
$c_3 = \text{biasNormConst}$ omits the $1/\sigma_h^4$ factor. -/
theorem appendix_b3_eq10_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ℱ : Filtration ℕ mΩ)
      (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → Unit → ℝ) (D : Fin 1 → Measure Unit)
      (Fᵢ : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → ℝ) (θStar : EuclideanSpace ℝ (Fin 1))
      (α γ : ℕ → ℝ) (h n : Fin 1 → ℕ → Ω → ℝ) (sData : Fin 1 → ℕ → Ω → Unit)
      (Φ θ : ℕ → Ω → EuclideanSpace ℝ (Fin 1))
      (θInit : Ω → EuclideanSpace ℝ (Fin 1)),
      NoiseAssumption P n 0 ∧
      PerturbationAssumption P Φ 1 1 ∧
      LocalLossAssumption f D Fᵢ 2 ∧
      ObjectiveSmoothnessAssumption Fᵢ F θStar 1 ∧
      StepSizeAssumption α γ ∧
      ChannelModelAssumption P h (1 / 10) (1 / 100) ∧
      RoundIndependenceAssumption P ℱ D h n sData Φ θInit ∧
      IsZoflIterate f (1 / 10) α γ h n sData Φ θInit θ ∧
      ∀ᵐ ω ∂P,
        biasNormConst 1 1 1 1 (1 / 100) (1 / 10) 0 * γ 0 <
          ‖estimatorBias P ℱ Fᵢ 1 (1 / 100) (1 / 10) γ h n Φ θ 0 ω‖ := by
  let φ : ℝ → ℝ := fun x ↦ 1 + Real.sin x
  have hφ_bdd : ∀ x, |φ x| ≤ 2 := fun x ↦ by
    have h1 := Real.neg_one_le_sin x
    have h2 := Real.sin_le_one x
    rw [abs_le]; constructor <;> linarith
  have hφ_lip : LipschitzWith 1 φ := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [φ, Real.dist_eq, NNReal.coe_one, one_mul, add_sub_add_left_eq_sub]
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul x y
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_const.add Real.contDiff_sin
  have hφ_d2 : ∀ x, |deriv (deriv φ) x| ≤ 1 := fun x ↦ by
    have hd1 : deriv φ = Real.cos := by
      ext z; exact ((Real.hasDerivAt_sin z).const_add 1).deriv
    have hd2 : deriv (deriv φ) x = -Real.sin x := by
      rw [hd1]; exact (Real.hasDerivAt_cos x).deriv
    rw [hd2, abs_neg]
    exact Real.abs_sin_le_one x
  have hφ_min : ∀ x, φ (-(Real.pi / 2)) ≤ φ x := fun x ↦ by
    simp only [φ, Real.sin_neg, Real.sin_pi_div_two]
    linarith [Real.neg_one_le_sin x]
  obtain ⟨Ω, mΩ, P, _, ℱ, f, D, Fᵢ, F, θStar, α, γ, h, n, sData, Φ, θ, θInit,
    hnoise, hpert, hloss, hsmooth, hstep, hchan, hind, hiter,
    hF0_bot, ⟨_, hγ0⟩, hFi_eq, _, hθ0_val, _, _, hh0_eq, hint_G, _⟩ :=
    exists_oneDevice_zofl_system φ (-(Real.pi / 2)) 0 2 1 (1 / 10) 1 1 (1 / 10) 1
      (by norm_num) zero_lt_one (by norm_num) zero_lt_one zero_lt_one (by norm_num)
      hφ_bdd hφ_lip hφ_c2 hφ_d2 hφ_min
  have hpert1 : PerturbationAssumption P Φ 1 1 := by simpa using hpert
  have hchan1 : ChannelModelAssumption P h (1 / 10) (1 / 100) := by
    convert hchan using 1; norm_num
  refine ⟨Ω, mΩ, P, inferInstance, ℱ, f, D, Fᵢ, F, θStar, α, γ, h, n, sData, Φ, θ, θInit,
    hnoise, hpert1, hloss, hsmooth, hstep, hchan1, hind, hiter, ?_⟩
  let remVec : Ω → EuclideanSpace ℝ (Fin 1) := fun ω' ↦
    (∑ i : Fin 1, h i 1 ω' * taylorRemainder Fᵢ (1 / 10) γ h n Φ θ i 0 ω') • Φ 0 ω'
  have hbot : P[remVec | ℱ 0] = fun _ ↦ ∫ ω', remVec ω' ∂P := by
    rw [hF0_bot, condExp_bot]
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hs0 : e0 0 = 1 := by simp [e0, EuclideanSpace.single]
  let G : ℝ → ℝ → ℝ := fun a b ↦ a * (100 * (Real.sin ((10 * a) * b) - (10 * a) * b)) * b
  have hrem_form : remVec = fun ω' ↦ G (h 0 0 ω') (Φ 0 ω' 0) • e0 := by
    ext ω' i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    have h0_eq : θ 0 ω' = 0 := by
      ext j; fin_cases j; simp [hθ0_val ω']
    have hn0 : n 0 0 ω' = 0 := (hh0_eq ω').2.1
    have hh1 : h 0 1 ω' = h 0 0 ω' := (hh0_eq ω').1
    have hgrad0 : gradient (normalizedLocalLoss Fᵢ (1 / 10) 0) (θ 0 ω') = (100 : ℝ) • e0 := by
      have hd : HasGradientAt (normalizedLocalLoss Fᵢ (1 / 10) 0) ((100 : ℝ) • e0) 0 := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have heq_f : normalizedLocalLoss Fᵢ (1 / 10) 0 =
            (fun t : ℝ ↦ 100 * φ t) ∘ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) := by
          ext z; simp [normalizedLocalLoss_apply, hFi_eq]; ring
        rw [heq_f]
        have hd1 : HasDerivAt (fun t : ℝ ↦ 100 * φ t) (100 * Real.cos 0) (0 : ℝ) := by
          simpa using (((Real.hasDerivAt_sin 0).const_add 1).const_mul 100)
        have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).toContinuousLinearMap 0 :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0).hasFDerivAt
        have hcomp := hd1.comp_hasFDerivAt 0 hd2
        simp only [Real.cos_zero, mul_one] at hcomp
        convert hcomp using 1
        ext v
        rw [InnerProductSpace.toDual_apply_apply, inner_smul_left]
        simp [e0, EuclideanSpace.inner_single_left]
      rw [h0_eq]
      exact hd.gradient
    have hθ' : perturbedModel (1 / 10) γ h n Φ θ 0 ω' =
        ((10 * h 0 0 ω') * Φ 0 ω' 0) • e0 := by
      ext j
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      have hsum1 : uplinkOneSignal (1 / 10) h n 0 ω' = 100 * h 0 0 ω' := by
        simp only [uplinkOneSignal_apply, Fin.sum_univ_one, hn0, add_zero]
        ring
      rw [perturbedModel_apply, PiLp.add_apply, PiLp.smul_apply, h0_eq, PiLp.zero_apply,
        zero_add, smul_eq_mul, hsum1, hγ0]
      simp_rw [PiLp.smul_apply, smul_eq_mul, hs0]
      ring
    have htr : taylorRemainder Fᵢ (1 / 10) γ h n Φ θ 0 0 ω' =
        100 * (Real.sin ((10 * h 0 0 ω') * Φ 0 ω' 0) - (10 * h 0 0 ω') * Φ 0 ω' 0) := by
      rw [taylorRemainder_def, hθ', hgrad0, h0_eq, sub_zero, inner_smul_left, inner_smul_right]
      have hsin0 : φ 0 = 1 := by simp [φ]
      have hnorm1 : normalizedLocalLoss Fᵢ (1 / 10) 0 0 = 100 := by
        simp [normalizedLocalLoss_apply, hFi_eq, hsin0]; norm_num
      have hnorm2 : normalizedLocalLoss Fᵢ (1 / 10) 0 (((10 * h 0 0 ω') * Φ 0 ω' 0) • e0) =
          100 * (1 + Real.sin ((10 * h 0 0 ω') * Φ 0 ω' 0)) := by
        simp only [normalizedLocalLoss_apply, hFi_eq, φ, PiLp.smul_apply, smul_eq_mul, hs0,
          mul_one]
        ring
      have hinner : ⟪e0, e0⟫_ℝ = 1 := by simp [e0]
      rw [hnorm1, hnorm2, hinner]
      simp only [starRingEnd_apply, star_trivial]
      ring
    simp only [remVec, G, Fin.sum_univ_one, PiLp.smul_apply, smul_eq_mul, hh1, htr, hs0]
    ring
  let v : ℝ≥0 := ⟨(1 / 10 : ℝ) ^ 2, sq_nonneg _⟩
  let ν : Measure ℝ := gaussianReal 0 v
  have : IsProbabilityMeasure ν := by
    dsimp only [ν]
    infer_instance
  have hG_eq : ∀ x : ℝ, G x 1 = 100 * (x * Real.sin (10 * x) - 10 * x ^ 2) := fun x ↦ by
    dsimp only [G]; rw [mul_one, mul_one]; ring
  have hG_neg : ∀ x : ℝ, G x (-1) = 100 * (x * Real.sin (10 * x) - 10 * x ^ 2) := fun x ↦ by
    dsimp only [G]
    rw [show 10 * x * -1 = -(10 * x) by ring, Real.sin_neg]
    ring
  have hL2_id : MemLp (fun x : ℝ ↦ x) 2 ν :=
    memLp_id_gaussianReal (μ := 0) (v := ⟨(1 / 10 : ℝ) ^ 2, sq_nonneg _⟩) 2
  have hint_sin : Integrable (fun x : ℝ ↦ x * Real.sin (10 * x)) ν := by
    refine (hL2_id.norm.integrable one_le_two).mono'
      ((continuous_id.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).measurable
        |>.aestronglyMeasurable) (ae_of_all ν fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg x) (Real.abs_sin_le_one _)
  have hint_sq : Integrable (fun x : ℝ ↦ 10 * x ^ 2) ν :=
    hL2_id.integrable_sq.const_mul 10
  have hint_diff : Integrable (fun x : ℝ ↦ 100 * (x * Real.sin (10 * x) - 10 * x ^ 2)) ν :=
    (hint_sin.sub hint_sq).const_mul 100
  have hGm1 : Measurable (fun x : ℝ ↦ G x 1) := by
    rw [show (fun x : ℝ ↦ G x 1) = fun x ↦ 100 * (x * Real.sin (10 * x) - 10 * x ^ 2) from
      funext hG_eq]
    exact (continuous_const.mul ((continuous_id.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).sub
      (continuous_const.mul (continuous_id.pow 2)))).measurable
  have hGm2 : Measurable (fun x : ℝ ↦ G x (-1)) := by
    rw [show (fun x : ℝ ↦ G x (-1)) = fun x ↦ 100 * (x * Real.sin (10 * x) - 10 * x ^ 2) from
      funext hG_neg]
    exact (continuous_const.mul ((continuous_id.mul
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).sub
      (continuous_const.mul (continuous_id.pow 2)))).measurable
  have hGi1 : Integrable (fun x : ℝ ↦ G x 1) ν := by
    simpa only [hG_eq] using hint_diff
  have hGi2 : Integrable (fun x : ℝ ↦ G x (-1)) ν := by
    simpa only [hG_neg] using hint_diff
  have hint_scalar_eq : ∫ ω', G (h 0 0 ω') (Φ 0 ω' 0) ∂P =
      100 * ((∫ x, x * Real.sin (10 * x) ∂ν) - 10 * (1 / 10 : ℝ) ^ 2) := by
    rw [hint_G G hGm1 hGm2 hGi1 hGi2]
    simp_rw [hG_eq, hG_neg]
    rw [← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul,
      integral_const_mul, integral_sub hint_sin hint_sq, integral_const_mul,
      integral_sq_gaussianReal_zero (1 / 10)]
  have hsin_int_le : ∫ x, x * Real.sin (10 * x) ∂ν ≤ Real.sqrt (2 / Real.pi) * (1 / 10) := by
    have hle := integral_mono hint_sin (hL2_id.norm.integrable one_le_two) fun x ↦ by
      calc
        x * Real.sin (10 * x) ≤ |x * Real.sin (10 * x)| := le_abs_self _
        _ = |x| * |Real.sin (10 * x)| := abs_mul _ _
        _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg x)
        _ = ‖x‖ := by simp [Real.norm_eq_abs]
    have habs_eq : ∫ x, ‖x‖ ∂ν = Real.sqrt (2 / Real.pi) * (1 / 10) := by
      simpa only [Real.norm_eq_abs] using integral_abs_gaussianReal (by norm_num : (0 : ℝ) < 1 / 10)
    linarith
  have hsqrt_lt : Real.sqrt (2 / Real.pi) < 4 / 5 := by
    have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
    nlinarith
  have hint_scalar_le : ∫ ω', G (h 0 0 ω') (Φ 0 ω' 0) ∂P ≤ -2 := by
    rw [hint_scalar_eq]
    linarith
  refine ae_of_all P fun ω ↦ ?_
  have hbias0 : ‖estimatorBias P ℱ Fᵢ 1 (1 / 100) (1 / 10) γ h n Φ θ 0 ω‖ ≥ 1 / 5 := by
    have h1 : (estimatorBias P ℱ Fᵢ 1 (1 / 100) (1 / 10) γ h n Φ θ 0 ω) 0 =
        (1 / 10 : ℝ) * ∫ ω', G (h 0 0 ω') (Φ 0 ω' 0) ∂P := by
      rw [estimatorBias_def, PiLp.smul_apply, smul_eq_mul]
      change ((1 / 10 : ℝ) ^ 4 / (1 * (1 / 100) * γ 0)) * (P[remVec | ℱ 0]) ω 0 = _
      rw [hbot, hγ0, hrem_form, integral_smul_const]
      simp only [PiLp.smul_apply, smul_eq_mul, hs0]
      ring
    have hcoord : |estimatorBias P ℱ Fᵢ 1 (1 / 100) (1 / 10) γ h n Φ θ 0 ω 0| ≤
        ‖estimatorBias P ℱ Fᵢ 1 (1 / 100) (1 / 10) γ h n Φ θ 0 ω‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (estimatorBias P ℱ Fᵢ 1 (1 / 100) (1 / 10) γ h n Φ θ 0 ω) 0
    have hneg : estimatorBias P ℱ Fᵢ 1 (1 / 100) (1 / 10) γ h n Φ θ 0 ω 0 ≤ -(1 / 5) := by
      linarith
    have habs : 1 / 5 ≤ |estimatorBias P ℱ Fᵢ 1 (1 / 100) (1 / 10) γ h n Φ θ 0 ω 0| := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    linarith
  have hprinted : biasNormConst 1 1 1 1 (1 / 100) (1 / 10) 0 * γ 0 < 1 / 5 := by
    rw [biasNormConst_def, hγ0]
    have h0 : ((1 / 10 : ℝ) ^ 4 - (1 / 100 : ℝ) ^ 2) = 0 := by norm_num
    rw [h0, Real.sqrt_zero]
    nlinarith [Real.sqrt_nonneg (2 / Real.pi)]
  linarith

end BiasNormBound

end Papers.arxiv_2401_17460
