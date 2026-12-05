module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, "Explicit estimates for the
   Stirling numbers of the second kind", arXiv:2407.08246v1, https://arxiv.org/abs/2407.08246v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08246.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Probabilistic Representations of Stirling Numbers of the Second Kind

This module formalizes the tilted geometric expectation identity and the three probabilistic
representations of the Stirling numbers of the second kind $S(n, m)$ established in Section 2 of
José A. Adell's preprint *Explicit estimates for the Stirling numbers of the second kind*
(`arXiv:2407.08246`), in Lean with standard Lean axioms.

## Main declarations

- Tilted geometric expectation identity:
  `integrable_pow_mul_geomSum`, `integral_pow_mul_geomSum`, `integral_rpow_mul_geomSum`,
  `integral_pow_mul_sum_of_iIndepFun`, `integral_rpow_mul_sum_of_iIndepFun`.
- First representation via the exponential weighted sum $S_m$:
  `stirlingSecond_eq_integral_expWeightedSum_div_factorial`,
  `stirlingSecond_eq_expectation_pow_div_factorial`.
- Second representation via the characteristic function of $W_m(q)$:
  `stirlingSecond_eq_integral_char_complex`, `stirlingSecond_eq_integral_char`,
  `stirlingSecond_mul_prefactor_eq_integral_char_complex`,
  `stirlingSecond_eq_integral_char_of_iIndepFun`.
- Discrete Fourier inversion and reduction from $W_m(q)$ to $V_{m-1}$:
  `fourier_inversion_nat_eq_probReal`, `integral_char_adellProdMeasure_eq_probReal`,
  `adellProdMeasure_real_geomSum_eq_adellVProdMeasure`.
- Third representation via the tail probability of $V_{m-1}$:
  `stirlingSecond_eq_prob_le`, `stirlingSecond_eq_prob_le_of_iIndepFun`.

## Source correspondence

Source file: `AdellARXIV2024.tex`:
- Lemma `\label{l1}`: `integral_pow_mul_geomSum`, `integral_rpow_mul_geomSum`,
  `integral_pow_mul_sum_of_iIndepFun`, `integral_rpow_mul_sum_of_iIndepFun`.
- Theorem `\label{th2}` (first equality):
  `stirlingSecond_eq_integral_expWeightedSum_div_factorial`,
  `stirlingSecond_eq_expectation_pow_div_factorial`.
- Theorem `\label{th2}` (second equality): `stirlingSecond_eq_integral_char_complex`,
  `stirlingSecond_eq_integral_char`, `stirlingSecond_eq_integral_char_of_iIndepFun`.
- Equation `(2.7)` and `(2.8)`: `fourier_inversion_nat_eq_probReal`,
  `integral_char_adellProdMeasure_eq_probReal`,
  `adellProdMeasure_real_geomSum_eq_adellVProdMeasure`.
- Theorem `\label{th2}` (third equality): `stirlingSecond_eq_prob_le`,
  `stirlingSecond_eq_prob_le_of_iIndepFun`.
-/

@[expose] public section

namespace Papers.arxiv_2407_08246

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Tilted Geometric Expectation Identity -/

section TiltedGeometric

private lemma integral_pow_mul_geomFailMeasure {q : ℝ} (hq : q ∈ Set.Ico (0 : ℝ) 1) {a : ℝ}
    (ha : 0 < a) (haq : a * q < 1) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) :
    ∫ k : ℕ, a ^ k * f k ∂geomFailMeasure q =
      (∫ k : ℕ, a ^ k ∂geomFailMeasure q) * ∫ k : ℕ, f k ∂geomFailMeasure (a * q) := by
  obtain ⟨C, hC⟩ := hf
  have hq_lt : q * |a| < 1 := by
    rw [abs_of_pos ha, mul_comm]
    exact haq
  have haq_mem : a * q ∈ Set.Ico (0 : ℝ) 1 := ⟨mul_nonneg ha.le hq.1, haq⟩
  have hp0 : geomFailProb q ≠ 0 := geomFailProb_ne_zero hq.2
  have hp0' : geomFailProb (a * q) ≠ 0 := geomFailProb_ne_zero haq
  have hp_coe : (geomFailProb q : ℝ) = 1 - q := coe_geomFailProb ⟨hq.1, hq.2.le⟩
  have hp_coe' : (geomFailProb (a * q) : ℝ) = 1 - a * q :=
    coe_geomFailProb ⟨haq_mem.1, haq_mem.2.le⟩
  have hint_lhs : Integrable (fun k : ℕ ↦ a ^ k * f k) (geomFailMeasure q) := by
    have hbd : Integrable (fun k : ℕ ↦ C * ‖a ^ k‖) (geomFailMeasure q) :=
      (integrable_pow_real_geomFailMeasure hq hq_lt).norm.const_mul C
    refine hbd.mono' (Measurable.of_discrete.aestronglyMeasurable) (ae_of_all _ fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (pow_nonneg ha.le k),
      abs_of_nonneg (pow_nonneg ha.le k), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC k) (pow_nonneg ha.le k)
  have hint_rhs : Integrable f (geomFailMeasure (a * q)) := by
    refine (integrable_const C).mono' (Measurable.of_discrete.aestronglyMeasurable)
      (ae_of_all _ fun k ↦ ?_)
    simpa only [Real.norm_eq_abs] using hC k
  have hint_lhs' : Integrable (fun k : ℕ ↦ a ^ k * f k) (geometricMeasure (geomFailProb q)) := by
    simpa only [geomFailMeasure_def] using hint_lhs
  have hint_rhs' : Integrable f (geometricMeasure (geomFailProb (a * q))) := by
    simpa only [geomFailMeasure_def] using hint_rhs
  have hsum_lhs :
      HasSum (fun k : ℕ ↦ ((1 - q) * q ^ k) * (a ^ k * f k))
        (∫ k : ℕ, a ^ k * f k ∂geomFailMeasure q) := by
    have hs := hasSum_integral_geometricMeasure hp0 hint_lhs'
    rw [← geomFailMeasure_def] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, hp_coe, sub_sub_cancel]
    ring
  have hsum_rhs :
      HasSum (fun k : ℕ ↦ ((1 - a * q) * (a * q) ^ k) * f k)
        (∫ k : ℕ, f k ∂geomFailMeasure (a * q)) := by
    have hs := hasSum_integral_geometricMeasure hp0' hint_rhs'
    rw [← geomFailMeasure_def] at hs
    refine hs.congr_fun fun k ↦ ?_
    rw [smul_eq_mul, hp_coe', sub_sub_cancel]
    ring
  have h1aq_ne : 1 - a * q ≠ 0 := sub_ne_zero.2 haq.ne'
  have hsum_scaled :
      HasSum (fun k : ℕ ↦ ((1 - q) * q ^ k) * (a ^ k * f k))
        (((1 - q) / (1 - a * q)) * ∫ k : ℕ, f k ∂geomFailMeasure (a * q)) := by
    refine (hsum_rhs.mul_left ((1 - q) / (1 - a * q))).congr_fun fun k ↦ ?_
    rw [mul_pow]
    have h1 :
        ((1 - q) / (1 - a * q)) * (((1 - a * q) * (a ^ k * q ^ k)) * f k) =
          (((1 - q) / (1 - a * q)) * (1 - a * q)) * (a ^ k * q ^ k * f k) := by
      ring
    rw [h1, div_mul_cancel₀ _ h1aq_ne]
    ring
  rw [integral_pow_real_geomFailMeasure hq hq_lt, mul_comm q a]
  exact hsum_lhs.unique hsum_scaled

/-- Integrability of $a^{\mathrm{geomSum}\,\omega} f(\mathrm{geomSum}\,\omega)$ under
`geomProdMeasure qs` for any bounded function $f : \mathbb{N} \to \mathbb{R}$, $a > 0$, and
$a q_j < 1$. -/
theorem integrable_pow_mul_geomSum {m : ℕ} {qs : Fin m → ℝ}
    (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) (haq : ∀ j, a * qs j < 1)
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) :
    Integrable (fun ω : Fin m → ℕ ↦ a ^ geomSum ω * f (geomSum ω)) (geomProdMeasure qs) := by
  obtain ⟨C, hC⟩ := hf
  have hq_lt : ∀ j, qs j * |a| < 1 := fun j ↦ by
    rw [abs_of_pos ha, mul_comm]
    exact haq j
  have hbd : Integrable (fun ω : Fin m → ℕ ↦ C * ‖a ^ geomSum ω‖) (geomProdMeasure qs) :=
    (integrable_pow_real_geomSum hqs hq_lt).norm.const_mul C
  refine hbd.mono' (Measurable.of_discrete.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (pow_nonneg ha.le _),
    abs_of_nonneg (pow_nonneg ha.le _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg ha.le _)

/-- Tilted geometric expectation identity: for failure probabilities $q_j \in [0, 1)$, $a > 0$
with $a q_j < 1$, and any bounded $f : \mathbb{N} \to \mathbb{R}$,
$$\int a^{\sum_j \omega_j} f\!\left(\sum_j \omega_j\right) \mathrm{d}(\mathrm{geomProdMeasure}\,qs)
  = \left(\int a^{\sum_j \omega_j} \mathrm{d}(\mathrm{geomProdMeasure}\,qs)\right)
    \int f\!\left(\sum_j \omega_j\right)
      \mathrm{d}(\mathrm{geomProdMeasure}\,(j \mapsto a q_j)).$$ -/
theorem integral_pow_mul_geomSum {m : ℕ} {qs : Fin m → ℝ}
    (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) (haq : ∀ j, a * qs j < 1)
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) :
    ∫ ω, a ^ geomSum ω * f (geomSum ω) ∂geomProdMeasure qs =
      (∫ ω, a ^ geomSum ω ∂geomProdMeasure qs) *
        ∫ ω, f (geomSum ω) ∂geomProdMeasure (fun j ↦ a * qs j) := by
  induction m generalizing f with
  | zero =>
    have hfun_lhs : (fun ω : Fin 0 → ℕ ↦ a ^ geomSum ω * f (geomSum ω)) = fun _ ↦ f 0 := by
      ext ω
      simp [geomSum_zero]
    have hfun_pow : (fun ω : Fin 0 → ℕ ↦ a ^ geomSum ω) = fun _ ↦ (1 : ℝ) := by
      ext ω
      simp [geomSum_zero]
    have hfun_rhs : (fun ω : Fin 0 → ℕ ↦ f (geomSum ω)) = fun _ ↦ f 0 := by
      ext ω
      simp [geomSum_zero]
    rw [hfun_lhs, hfun_pow, hfun_rhs]
    simp [measureReal_def]
  | succ m ih =>
    obtain ⟨C, hC⟩ := hf
    let qs' : Fin m → ℝ := fun j ↦ qs j.succ
    have hqs' : ∀ j, qs' j ∈ Set.Ico (0 : ℝ) 1 := fun j ↦ hqs j.succ
    have haq' : ∀ j, a * qs' j < 1 := fun j ↦ haq j.succ
    let e : (Fin (m + 1) → ℕ) ≃ᵐ ℕ × (Fin m → ℕ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℕ) 0
    have hmp :
        MeasurePreserving e.symm ((geomFailMeasure (qs 0)).prod (geomProdMeasure qs'))
          (geomProdMeasure qs) := by
      have h0 := (measurePreserving_piFinSuccAbove (fun j ↦ geomFailMeasure (qs j)) 0).symm
      simpa only [geomProdMeasure_def, Fin.zero_succAbove, qs'] using h0
    have hmp' :
        MeasurePreserving e.symm
          ((geomFailMeasure (a * qs 0)).prod (geomProdMeasure (fun j ↦ a * qs' j)))
          (geomProdMeasure (fun j ↦ a * qs j)) := by
      have h0 := (measurePreserving_piFinSuccAbove
        (fun j ↦ geomFailMeasure (a * qs j)) 0).symm
      simpa only [geomProdMeasure_def, Fin.zero_succAbove, qs'] using h0
    have hsum_cons (k : ℕ) (ω : Fin m → ℕ) :
        geomSum (e.symm (k, ω)) = k + geomSum ω := by
      rw [geomSum_def, geomSum_def, Fin.sum_univ_succ]
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hint_lhs_prod :
        Integrable (fun p : ℕ × (Fin m → ℕ) ↦
            a ^ (p.1 + geomSum p.2) * f (p.1 + geomSum p.2))
          ((geomFailMeasure (qs 0)).prod (geomProdMeasure qs')) := by
      have hint0 := integrable_pow_mul_geomSum hqs ha haq ⟨C, hC⟩
      have hcomp := (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 hint0
      refine hcomp.congr (ae_of_all _ fun p ↦ ?_)
      simp only [Function.comp_def, hsum_cons]
    have hint_rhs_prod :
        Integrable (fun p : ℕ × (Fin m → ℕ) ↦ f (p.1 + geomSum p.2))
          ((geomFailMeasure (a * qs 0)).prod (geomProdMeasure (fun j ↦ a * qs' j))) := by
      have hint0 : Integrable (fun ω : Fin (m + 1) → ℕ ↦ f (geomSum ω))
          (geomProdMeasure (fun j ↦ a * qs j)) :=
        (integrable_const C).mono' (Measurable.of_discrete.aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hC _)
      have hcomp := (hmp'.integrable_comp_emb e.symm.measurableEmbedding).2 hint0
      refine hcomp.congr (ae_of_all _ fun p ↦ ?_)
      simp only [Function.comp_def, hsum_cons]
    have h_lhs_step :
        ∫ ω, a ^ geomSum ω * f (geomSum ω) ∂geomProdMeasure qs =
          ∫ k : ℕ, a ^ k *
            ∫ ω : Fin m → ℕ, a ^ geomSum ω * f (k + geomSum ω) ∂geomProdMeasure qs'
            ∂geomFailMeasure (qs 0) := by
      rw [← hmp.integral_comp']
      have hfun_comp :
          (fun p : ℕ × (Fin m → ℕ) ↦
              a ^ geomSum (e.symm p) * f (geomSum (e.symm p))) =
            fun p ↦ a ^ (p.1 + geomSum p.2) * f (p.1 + geomSum p.2) := by
        ext p
        rw [hsum_cons]
      change ∫ p : ℕ × (Fin m → ℕ), a ^ geomSum (e.symm p) * f (geomSum (e.symm p))
          ∂((geomFailMeasure (qs 0)).prod (geomProdMeasure qs')) = _
      rw [hfun_comp, integral_prod _ hint_lhs_prod]
      refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
      dsimp only
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [pow_add]
      ring
    have h_ih_step (k : ℕ) :
        ∫ ω : Fin m → ℕ, a ^ geomSum ω * f (k + geomSum ω) ∂geomProdMeasure qs' =
          (∫ ω : Fin m → ℕ, a ^ geomSum ω ∂geomProdMeasure qs') *
            ∫ ω : Fin m → ℕ, f (k + geomSum ω) ∂geomProdMeasure (fun j ↦ a * qs' j) :=
      ih hqs' haq' ⟨C, fun n ↦ hC (k + n)⟩
    let h : ℕ → ℝ := fun k ↦
      ∫ ω : Fin m → ℕ, f (k + geomSum ω) ∂geomProdMeasure (fun j ↦ a * qs' j)
    have hh_bd : ∃ C' : ℝ, ∀ k : ℕ, |h k| ≤ C' := by
      refine ⟨max C 0, fun k ↦ ?_⟩
      dsimp only [h]
      have hle :
          ‖∫ ω : Fin m → ℕ, f (k + geomSum ω) ∂geomProdMeasure (fun j ↦ a * qs' j)‖ ≤
            (max C 0) * (geomProdMeasure (fun j ↦ a * qs' j)).real Set.univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact (hC _).trans (le_max_left C 0))
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hle
    have h1d := integral_pow_mul_geomFailMeasure (hqs 0) ha (haq 0) hh_bd
    have h_pow_split :
        (∫ ω : Fin (m + 1) → ℕ, a ^ geomSum ω ∂geomProdMeasure qs) =
          (∫ k : ℕ, a ^ k ∂geomFailMeasure (qs 0)) *
            (∫ ω : Fin m → ℕ, a ^ geomSum ω ∂geomProdMeasure qs') := by
      rw [← hmp.integral_comp']
      have hfun : (fun p : ℕ × (Fin m → ℕ) ↦ a ^ geomSum (e.symm p)) =
          fun p ↦ a ^ p.1 * a ^ geomSum p.2 := by
        ext p
        rw [hsum_cons, pow_add]
      change ∫ p : ℕ × (Fin m → ℕ), a ^ geomSum (e.symm p)
          ∂((geomFailMeasure (qs 0)).prod (geomProdMeasure qs')) = _
      rw [hfun]
      exact integral_prod_mul (fun k : ℕ ↦ a ^ k) (fun ω : Fin m → ℕ ↦ a ^ geomSum ω)
    have h_rhs_split :
        (∫ ω : Fin (m + 1) → ℕ, f (geomSum ω) ∂geomProdMeasure (fun j ↦ a * qs j)) =
          ∫ k : ℕ, h k ∂geomFailMeasure (a * qs 0) := by
      rw [← hmp'.integral_comp']
      have hfun : (fun p : ℕ × (Fin m → ℕ) ↦ f (geomSum (e.symm p))) =
          fun p ↦ f (p.1 + geomSum p.2) := by
        ext p
        rw [hsum_cons]
      change ∫ p : ℕ × (Fin m → ℕ), f (geomSum (e.symm p))
          ∂((geomFailMeasure (a * qs 0)).prod (geomProdMeasure (fun j ↦ a * qs' j))) = _
      rw [hfun, integral_prod _ hint_rhs_prod]
    calc
      ∫ ω, a ^ geomSum ω * f (geomSum ω) ∂geomProdMeasure qs
          = ∫ k : ℕ, a ^ k * ((∫ ω, a ^ geomSum ω ∂geomProdMeasure qs') * h k)
              ∂geomFailMeasure (qs 0) := by
            rw [h_lhs_step]
            refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
            dsimp only
            rw [h_ih_step k]
      _ = (∫ ω, a ^ geomSum ω ∂geomProdMeasure qs') *
            ∫ k : ℕ, a ^ k * h k ∂geomFailMeasure (qs 0) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
            dsimp only
            ring
      _ = (∫ ω, a ^ geomSum ω ∂geomProdMeasure qs') *
            ((∫ k : ℕ, a ^ k ∂geomFailMeasure (qs 0)) *
              ∫ k : ℕ, h k ∂geomFailMeasure (a * qs 0)) := by
            rw [h1d]
      _ = (∫ ω, a ^ geomSum ω ∂geomProdMeasure qs) *
            ∫ ω, f (geomSum ω) ∂geomProdMeasure (fun j ↦ a * qs j) := by
            rw [h_pow_split, h_rhs_split]
            ring

/-- Real-exponent form of the tilted geometric expectation identity under `geomProdMeasure qs`. -/
theorem integral_rpow_mul_geomSum {m : ℕ} {qs : Fin m → ℝ}
    (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) (haq : ∀ j, a * qs j < 1)
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) :
    ∫ ω, a ^ (geomSum ω : ℝ) * f (geomSum ω) ∂geomProdMeasure qs =
      (∫ ω, a ^ (geomSum ω : ℝ) ∂geomProdMeasure qs) *
        ∫ ω, f (geomSum ω) ∂geomProdMeasure (fun j ↦ a * qs j) := by
  simp_rw [Real.rpow_natCast]
  exact integral_pow_mul_geomSum hqs ha haq hf

/-- Tilted geometric expectation identity for arbitrary sequences of independent geometric random
variables on probability spaces. -/
theorem integral_pow_mul_sum_of_iIndepFun {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {m : ℕ} {qs : Fin m → ℝ}
    (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) (haq : ∀ j, a * qs j < 1)
    {X : Fin m → Ω → ℕ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) (geomFailMeasure (qs j)) P)
    {X' : Fin m → Ω' → ℕ} (hX'_ind : iIndepFun X' P')
    (hX'_law : ∀ j, HasLaw (X' j) (geomFailMeasure (a * qs j)) P')
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) :
    ∫ ω, a ^ (∑ j : Fin m, X j ω) * f (∑ j : Fin m, X j ω) ∂P =
      (∫ ω, a ^ (∑ j : Fin m, X j ω) ∂P) * ∫ ω', f (∑ j : Fin m, X' j ω') ∂P' := by
  have hpi := hasLaw_geomProdMeasure_of_iIndepFun hX_ind hX_law
  have hpi' := hasLaw_geomProdMeasure_of_iIndepFun hX'_ind hX'_law
  have h1 :
      ∫ ω, a ^ (∑ j : Fin m, X j ω) * f (∑ j : Fin m, X j ω) ∂P =
        ∫ y : Fin m → ℕ, a ^ geomSum y * f (geomSum y) ∂geomProdMeasure qs := by
    have heq := hpi.integral_comp (f := fun y : Fin m → ℕ ↦ a ^ geomSum y * f (geomSum y))
      Measurable.of_discrete.aestronglyMeasurable
    simpa only [Function.comp_def, geomSum_def] using heq
  have h2 :
      ∫ ω, a ^ (∑ j : Fin m, X j ω) ∂P =
        ∫ y : Fin m → ℕ, a ^ geomSum y ∂geomProdMeasure qs := by
    have heq := hpi.integral_comp (f := fun y : Fin m → ℕ ↦ a ^ geomSum y)
      Measurable.of_discrete.aestronglyMeasurable
    simpa only [Function.comp_def, geomSum_def] using heq
  have h3 :
      ∫ ω', f (∑ j : Fin m, X' j ω') ∂P' =
        ∫ y : Fin m → ℕ, f (geomSum y) ∂geomProdMeasure (fun j ↦ a * qs j) := by
    have heq := hpi'.integral_comp (f := fun y : Fin m → ℕ ↦ f (geomSum y))
      Measurable.of_discrete.aestronglyMeasurable
    simpa only [Function.comp_def, geomSum_def] using heq
  rw [h1, h2, h3]
  exact integral_pow_mul_geomSum hqs ha haq hf

/-- Real-exponent form of the tilted geometric expectation identity for arbitrary sequences of
independent geometric random variables on probability spaces. -/
theorem integral_rpow_mul_sum_of_iIndepFun {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {P' : Measure Ω'} {m : ℕ} {qs : Fin m → ℝ}
    (hqs : ∀ j, qs j ∈ Set.Ico (0 : ℝ) 1) {a : ℝ} (ha : 0 < a) (haq : ∀ j, a * qs j < 1)
    {X : Fin m → Ω → ℕ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ j, HasLaw (X j) (geomFailMeasure (qs j)) P)
    {X' : Fin m → Ω' → ℕ} (hX'_ind : iIndepFun X' P')
    (hX'_law : ∀ j, HasLaw (X' j) (geomFailMeasure (a * qs j)) P')
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) :
    ∫ ω, a ^ ((∑ j : Fin m, X j ω : ℕ) : ℝ) * f (∑ j : Fin m, X j ω) ∂P =
      (∫ ω, a ^ ((∑ j : Fin m, X j ω : ℕ) : ℝ) ∂P) *
        ∫ ω', f (∑ j : Fin m, X' j ω') ∂P' := by
  simp_rw [Real.rpow_natCast]
  exact integral_pow_mul_sum_of_iIndepFun hqs ha haq hX_ind hX_law hX'_ind hX'_law hf

end TiltedGeometric

/-! ### Three Probabilistic Representations of Stirling Numbers -/

section StirlingRepresentations

/-- First probabilistic representation: for $m \le n$,
$$S(n, m) = \frac{\mathbb{E}[S_m^{n-m}]}{(n-m)!},$$
where $S_m = \sum_{j=1}^m j T_j$ for independent unit-rate exponential random variables $T_j$. -/
theorem stirlingSecond_eq_integral_expWeightedSum_div_factorial {m n : ℕ} (hmn : m ≤ n) :
    (n.stirlingSecond m : ℝ) =
      (∫ ω, expWeightedSum m ω ^ (n - m) ∂expProdMeasure m) / ((n - m).factorial : ℝ) := by
  let r : ℝ := ((m : ℝ) + 1)⁻¹
  have hr : 0 < r := by positivity
  have hcoeff := eq_of_hasSum_pow hr
    (a := fun k : ℕ ↦ (Nat.stirlingSecond (m + k) m : ℂ))
    (b := fun k : ℕ ↦
      ((∫ ω, expWeightedSum m ω ^ k ∂expProdMeasure m : ℝ) : ℂ) / (k.factorial : ℂ))
    (f := fun z : ℂ ↦ ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * z)⁻¹)
    (fun z hz ↦ by
      have hm_norm : (m : ℝ) * ‖z‖ < 1 := by
        calc
          (m : ℝ) * ‖z‖ ≤ (m : ℝ) * r := mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg m)
          _ < 1 := by
            dsimp only [r]
            rw [mul_inv_lt_iff₀ (by positivity)]
            linarith
      exact hasSum_stirlingSecond_shifted m hm_norm)
    (fun z hz ↦ by
      have hm_norm : (m : ℝ) * ‖z‖ < 1 := by
        calc
          (m : ℝ) * ‖z‖ ≤ (m : ℝ) * r := mul_le_mul_of_nonneg_left hz.le (Nat.cast_nonneg m)
          _ < 1 := by
            dsimp only [r]
            rw [mul_inv_lt_iff₀ (by positivity)]
            linarith
      refine (hasSum_exp_mul_expWeightedSum_eq_prod m hm_norm).congr_fun fun k ↦ ?_
      ring)
    (n - m)
  rw [Nat.add_sub_of_le hmn] at hcoeff
  have hcast : ((n.stirlingSecond m : ℝ) : ℂ) =
      (((∫ ω, expWeightedSum m ω ^ (n - m) ∂expProdMeasure m) / ((n - m).factorial : ℝ) : ℝ) :
        ℂ) := by
    simpa only [Complex.ofReal_natCast, Complex.ofReal_div] using hcoeff
  exact Complex.ofReal_inj.1 hcast

/-- General probability-space version of the exponential moment representation for $S(n, m)$
when $m \le n$. -/
theorem stirlingSecond_eq_expectation_pow_div_factorial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hmn : m ≤ n) {T : Fin m → Ω → ℝ} (hT_ind : iIndepFun T P)
    (hT_law : ∀ j : Fin m, HasLaw (T j) (expMeasure (1 : ℝ)) P) :
    (n.stirlingSecond m : ℝ) =
      (∫ ω, (∑ j : Fin m, ((j : ℕ) + 1 : ℝ) * T j ω) ^ (n - m) ∂P) /
        ((n - m).factorial : ℝ) := by
  have hpi := hasLaw_expProdMeasure_of_iIndepFun hT_ind hT_law
  have heq := hpi.integral_comp (f := fun ω : expWeightedSpace m ↦ expWeightedSum m ω ^ (n - m))
    ((measurable_expWeightedSum m).pow_const (n - m)).aestronglyMeasurable
  have heq' :
      ∫ ω, (∑ j : Fin m, ((j : ℕ) + 1 : ℝ) * T j ω) ^ (n - m) ∂P =
        ∫ ω, expWeightedSum m ω ^ (n - m) ∂expProdMeasure m := by
    simpa only [Function.comp_def, expWeightedSum_def] using heq
  rw [heq']
  exact stirlingSecond_eq_integral_expWeightedSum_div_factorial hmn

private lemma adell_prod_factor_eq {m : ℕ} (hm : 1 ≤ m) (q : ℝ) :
    (∏ j : Fin m, (1 - (adellQ q m j : ℂ))) =
      ((m : ℂ) ^ m)⁻¹ * ∏ j : Fin m, ((m : ℂ) - (q : ℂ) * (((j : ℕ) + 1 : ℝ) : ℂ)) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hterm (j : Fin m) :
      (1 - (adellQ q m j : ℂ)) =
        (m : ℂ)⁻¹ * ((m : ℂ) - (q : ℂ) * (((j : ℕ) + 1 : ℝ) : ℂ)) := by
    rw [adellQ_def]
    push_cast
    field_simp [hm_ne]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    inv_pow]

private lemma adell_factor_ne_zero {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (∏ j : Fin m, ((m : ℂ) - (q : ℂ) * (((j : ℕ) + 1 : ℝ) : ℂ))) ≠ 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  refine Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_
  have hj_le : ((j : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hlt : q * ((j : ℕ) + 1 : ℝ) < m := by
    calc
      q * ((j : ℕ) + 1 : ℝ) ≤ q * m := mul_le_mul_of_nonneg_left hj_le hq.1.le
      _ < 1 * m := mul_lt_mul_of_pos_right hq.2 hm_pos
      _ = (m : ℝ) := one_mul (m : ℝ)
  have hreal_ne : (m : ℝ) - q * ((j : ℕ) + 1 : ℝ) ≠ 0 := sub_ne_zero.2 hlt.ne'
  have hcast :
      ((m : ℂ) - (q : ℂ) * (((j : ℕ) + 1 : ℝ) : ℂ)) =
        (((m : ℝ) - q * ((j : ℕ) + 1 : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast]
  exact Complex.ofReal_ne_zero.2 hreal_ne

/-- Complex form of the second probabilistic representation: for $1 \le m \le n$ and $q \in (0, 1)$,
$$S(n, m) = \frac{m^n}{q^{n-m} \prod_{j=1}^m (m - q j)}
  \frac{1}{2\pi} \int_{-\pi}^{\pi} \mathbb{E}\!\left[e^{i \theta (W_m(q) - (n - m))}\right]
  \,\mathrm{d}\theta.$$ -/
theorem stirlingSecond_eq_integral_char_complex {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (n.stirlingSecond m : ℂ) =
      (((m : ℝ) ^ n / (q ^ (n - m) * ∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ))) : ℝ) : ℂ) *
        ((1 / (2 * (Real.pi : ℂ))) *
          ∫ θ in -Real.pi..Real.pi,
            ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - ((n - m : ℕ) : ℂ)))
              ∂adellProdMeasure m q) := by
  have hq_ico : q ∈ Set.Ico (0 : ℝ) 1 := ⟨hq.1.le, hq.2⟩
  have hadell_ico : ∀ j : Fin m, adellQ q m j ∈ Set.Ico (0 : ℝ) 1 := adellQ_mem_Ico hq_ico m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.1.ne'
  let z : ℝ → ℂ := fun θ ↦ ((q / m : ℝ) : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm (θ : ℝ) : ‖z θ‖ = q / m := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hq.1.le hm_pos.le),
      Complex.norm_exp_I_mul_ofReal, mul_one]
  have hm_z (θ : ℝ) : (m : ℝ) * ‖z θ‖ < 1 := by
    rw [hz_norm θ, mul_div_cancel₀ _ hm_pos.ne']
    exact hq.2
  have hden_ne : (∏ j : Fin m, (1 - (adellQ q m j : ℂ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_
    have hlt : adellQ q m j < 1 := (hadell_ico j).2
    exact sub_ne_zero.2 fun h1 ↦ hlt.ne (Complex.ofReal_inj.1 h1.symm)
  have h_integrand (θ : ℝ) :
      Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
          ((z θ) ^ m / ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * (z θ))) =
        (((q / m : ℂ) ^ m) / ∏ j : Fin m, (1 - (adellQ q m j : ℂ))) *
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - ((n - m : ℕ) : ℂ)))
            ∂adellProdMeasure m q := by
    have hzm : (z θ) ^ m = ((q / m : ℂ) ^ m) * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) := by
      dsimp only [z]
      rw [mul_pow, Complex.ofReal_div, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
      congr 2
      ring
    have hprod_den :
        (∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * (z θ))) =
          ∏ j : Fin m, (1 - (adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [z]
      rw [adellQ_def]
      push_cast
      ring
    have hchar := integral_exp_I_mul_geomSum hadell_ico θ
    rw [← adellProdMeasure_def] at hchar
    have hchar_fac :
        (∏ j : Fin m, (1 - (adellQ q m j : ℂ))) *
            (∏ j : Fin m, (1 - (adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))⁻¹ =
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * (geomSum ω : ℂ)) ∂adellProdMeasure m q := by
      rw [hchar, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv]
    have h_exp_shift :
        Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
            Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) *
            ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * (geomSum ω : ℂ)) ∂adellProdMeasure m q =
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - ((n - m : ℕ) : ℂ)))
            ∂adellProdMeasure m q := by
      rw [← Complex.exp_add, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      rw [← Complex.exp_add, Nat.cast_sub hmn]
      congr 1
      ring
    have hinv :
        ((∏ j : Fin m, (1 - (adellQ q m j : ℂ)))⁻¹ *
            (∏ j : Fin m, (1 - (adellQ q m j : ℂ))) *
            (∏ j : Fin m, (1 - (adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))⁻¹) =
          (∏ j : Fin m, (1 - (adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))⁻¹ := by
      rw [inv_mul_cancel₀ hden_ne, one_mul]
    calc
      Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
          ((z θ) ^ m / ∏ j : Fin m, (1 - (((j : ℕ) + 1 : ℝ) : ℂ) * (z θ)))
          = Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
              (((q / m : ℂ) ^ m * Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ))) *
                (∏ j : Fin m,
                  (1 - (adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))⁻¹) := by
            rw [hzm, hprod_den, div_eq_mul_inv]
      _ = ((q / m : ℂ) ^ m *
            (Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
              Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)))) *
            ((∏ j : Fin m, (1 - (adellQ q m j : ℂ)))⁻¹ *
              (∏ j : Fin m, (1 - (adellQ q m j : ℂ))) *
              (∏ j : Fin m,
                (1 - (adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))⁻¹) := by
            rw [hinv]
            ring
      _ = (((q / m : ℂ) ^ m) / ∏ j : Fin m, (1 - (adellQ q m j : ℂ))) *
            (Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
              Complex.exp (Complex.I * (θ : ℂ) * (m : ℂ)) *
              ((∏ j : Fin m, (1 - (adellQ q m j : ℂ))) *
                (∏ j : Fin m,
                  (1 - (adellQ q m j : ℂ) * Complex.exp (Complex.I * (θ : ℂ))))⁻¹)) := by
            rw [div_eq_mul_inv]
            ring
      _ = (((q / m : ℂ) ^ m) / ∏ j : Fin m, (1 - (adellQ q m j : ℂ))) *
            ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - ((n - m : ℕ) : ℂ)))
              ∂adellProdMeasure m q := by
            rw [hchar_fac, h_exp_shift]
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    ((Nat.stirlingSecond (m + k) m : ℂ) * (q / m : ℂ) ^ (m + k)) *
      Complex.exp (((((m + k : ℤ) - (n : ℤ) : ℤ) : ℂ)) * (θ : ℂ) * Complex.I)
  let bound : ℕ → ℝ → ℝ := fun k _ ↦
    (Nat.stirlingSecond (m + k) m : ℝ) * (q / m) ^ (m + k)
  have hF_point (θ : ℝ) :
      HasSum (fun k : ℕ ↦ F k θ)
        ((((q / m : ℂ) ^ m) / ∏ j : Fin m, (1 - (adellQ q m j : ℂ))) *
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - ((n - m : ℕ) : ℂ)))
            ∂adellProdMeasure m q) := by
    rw [← h_integrand θ]
    have hs := (hasSum_stirlingSecond_ogf_add m (hm_z θ)).mul_left
      (Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))))
    refine hs.congr_fun fun k ↦ ?_
    dsimp only [F, z]
    rw [mul_pow, Complex.ofReal_div, Complex.ofReal_natCast, ← Complex.exp_nat_mul]
    have hmul_exp :
        Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
            Complex.exp (((m + k : ℕ) : ℂ) * (Complex.I * (θ : ℂ))) =
          Complex.exp (((((m + k : ℤ) - (n : ℤ) : ℤ) : ℂ)) * (θ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← hmul_exp]
    ring
  have h_summ_c :
      Summable (fun k : ℕ ↦ ((Nat.stirlingSecond (m + k) m : ℝ) * (q / m) ^ (m + k) : ℂ)) := by
    have hz0 : (m : ℝ) * ‖((q / m : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hq.1.le hm_pos.le),
        mul_div_cancel₀ _ hm_pos.ne']
      exact hq.2
    have hsum0 := (hasSum_stirlingSecond_ogf_add m hz0).summable
    refine hsum0.congr fun k ↦ ?_
    push_cast
    rfl
  have h_summ_r : Summable (fun k : ℕ ↦ bound k 0) := by
    have hre := Complex.reCLM.summable h_summ_c
    refine hre.congr fun k ↦ ?_
    dsimp only [bound]
    norm_cast
  have hF_meas :
      ∀ k, AEStronglyMeasurable (F k) (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) := fun k ↦ by
    dsimp only [F]
    fun_prop
  have h_bound : ∀ k, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (-Real.pi) Real.pi → ‖F k θ‖ ≤ bound k θ := by
    intro k
    filter_upwards with θ _
    dsimp only [F, bound]
    have hnorm1 : ‖Complex.exp (((((m + k : ℤ) - (n : ℤ) : ℤ) : ℂ)) * (θ : ℂ) * Complex.I)‖ =
        1 := by
      rw [mul_assoc, mul_comm ((θ : ℂ)) Complex.I, ← mul_assoc]
      have harg : ((((m + k : ℤ) - (n : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) =
          Complex.I * ((((m + k : ℤ) - (n : ℤ) : ℤ) * θ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg, Complex.norm_exp_I_mul_ofReal]
    rw [norm_mul, hnorm1, mul_one]
    have hnonneg : 0 ≤ (Nat.stirlingSecond (m + k) m : ℝ) * (q / m) ^ (m + k) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (div_nonneg hq.1.le hm_pos.le) _)
    norm_cast
    rw [Real.norm_of_nonneg hnonneg]
  have hbd_int :
      IntervalIntegrable (fun t : ℝ ↦ ∑' n : ℕ, bound n t) volume (-Real.pi) Real.pi := by
    have heq : (fun t : ℝ ↦ ∑' n : ℕ, bound n t) = fun _ ↦ ∑' n : ℕ, bound n 0 := rfl
    rw [heq]
    exact intervalIntegrable_const
  have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
    (a := -Real.pi) (b := Real.pi) (μ := volume) bound hF_meas h_bound
    (ae_of_all _ fun _ _ ↦ h_summ_r) hbd_int (ae_of_all _ fun θ _ ↦ hF_point θ)
  have h_int_sum :
      HasSum (fun k : ℕ ↦ ∫ θ in -Real.pi..Real.pi, F k θ)
        ((Nat.stirlingSecond n m : ℂ) * (q / m : ℂ) ^ n * (2 * (Real.pi : ℂ))) := by
    refine (hasSum_ite_eq (n - m)
      ((Nat.stirlingSecond n m : ℂ) * (q / m : ℂ) ^ n * (2 * (Real.pi : ℂ)))).congr_fun
      fun k ↦ ?_
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, TauCeti.integral_cexp_intCast_mul_mul_I]
    split_ifs with hsub hk
    · rw [hk, Nat.add_sub_of_le hmn]
    · exfalso; omega
    · exfalso; omega
    · simp
  have heq_global := h_int_sum.unique hdom
  rw [intervalIntegral.integral_const_mul] at heq_global
  rw [adell_prod_factor_eq hm q] at heq_global
  have hprod_ne := adell_factor_ne_zero hm hq
  have hpi_ne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hpow_split : (q : ℂ) ^ n = (q : ℂ) ^ m * (q : ℂ) ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  have hqnm_ne : (q : ℂ) ^ (n - m) ≠ 0 := pow_ne_zero _ hq_ne
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast,
    Complex.ofReal_prod, Complex.ofReal_sub]
  calc
    (n.stirlingSecond m : ℂ)
        = ((Nat.stirlingSecond n m : ℂ) * (q / m : ℂ) ^ n * (2 * (Real.pi : ℂ))) /
            ((q / m : ℂ) ^ n * (2 * (Real.pi : ℂ))) := by
          field_simp [hq_ne, hm_ne, hpi_ne]
    _ = (((q / m : ℂ) ^ m /
          (((m : ℂ) ^ m)⁻¹ * ∏ j : Fin m, ((m : ℂ) - (q : ℂ) * (((j : ℕ) + 1 : ℝ) : ℂ)))) *
          ∫ θ in -Real.pi..Real.pi,
            ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - ((n - m : ℕ) : ℂ)))
              ∂adellProdMeasure m q) / ((q / m : ℂ) ^ n * (2 * (Real.pi : ℂ))) := by
          rw [heq_global]
    _ = ((m : ℂ) ^ n /
          ((q : ℂ) ^ (n - m) * ∏ j : Fin m, ((m : ℂ) - (q : ℂ) * (((j : ℕ) + 1 : ℝ) : ℂ)))) *
          ((1 / (2 * (Real.pi : ℂ))) *
            ∫ θ in -Real.pi..Real.pi,
              ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - ((n - m : ℕ) : ℂ)))
                ∂adellProdMeasure m q) := by
          rw [div_pow, div_pow, hpow_split]
          field_simp [hq_ne, hm_ne, hprod_ne, hpi_ne, hqnm_ne]

/-- Rearranged complex identity linking the normalized Stirling number directly to the
characteristic-function integral over $[-\pi, \pi]$. -/
theorem stirlingSecond_mul_prefactor_eq_integral_char_complex {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ((((q ^ (n - m) * ∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ))) / (m : ℝ) ^ n) *
        (n.stirlingSecond m : ℝ) : ℝ) : ℂ) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in -Real.pi..Real.pi,
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - ((n - m : ℕ) : ℂ)))
            ∂adellProdMeasure m q := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq.1.ne'
  have hprod_ne := adell_factor_ne_zero hm hq
  have hmain := stirlingSecond_eq_integral_char_complex hm hmn hq
  let P : ℂ := ∏ j : Fin m, ((m : ℂ) - (q : ℂ) * (((j : ℕ) + 1 : ℝ) : ℂ))
  have hP_cast :
      ((∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ)) : ℝ) : ℂ) = P := by
    dsimp only [P]
    simp only [Complex.ofReal_prod, Complex.ofReal_sub, Complex.ofReal_natCast,
      Complex.ofReal_mul]
  have hlhs_cast :
      ((((q ^ (n - m) * ∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ))) / (m : ℝ) ^ n) *
          (n.stirlingSecond m : ℝ) : ℝ) : ℂ) =
        (((q : ℂ) ^ (n - m) * P) / (m : ℂ) ^ n) * (n.stirlingSecond m : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast, hP_cast]
  have hrhs_cast :
      (((m : ℝ) ^ n / (q ^ (n - m) * ∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ))) : ℝ) :
          ℂ) =
        (m : ℂ) ^ n / ((q : ℂ) ^ (n - m) * P) := by
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, hP_cast]
  rw [hrhs_cast] at hmain
  rw [hlhs_cast, hmain]
  have hqnm_ne : (q : ℂ) ^ (n - m) ≠ 0 := pow_ne_zero _ hq_ne
  have hmn_ne : (m : ℂ) ^ n ≠ 0 := pow_ne_zero _ hm_ne
  rw [← mul_assoc]
  have hcancel :
      (((q : ℂ) ^ (n - m) * P) / (m : ℂ) ^ n) * ((m : ℂ) ^ n / ((q : ℂ) ^ (n - m) * P)) =
        1 := by
    field_simp [hmn_ne, hqnm_ne, hprod_ne]
    exact div_self hprod_ne
  rw [hcancel, one_mul]

/-- Second probabilistic representation: for $1 \le m \le n$ and $q \in (0, 1)$,
$$S(n, m) = \frac{m^n}{q^{n-m} \prod_{j=1}^m (m - q j)}
  \frac{1}{2\pi} \mathrm{Re}
  \int_{-\pi}^{\pi} \mathbb{E}\!\left[e^{i \theta (W_m(q) - (n - m))}\right]
  \,\mathrm{d}\theta.$$ -/
theorem stirlingSecond_eq_integral_char {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (n.stirlingSecond m : ℝ) =
      ((m : ℝ) ^ n / (q ^ (n - m) * ∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ)))) *
        ((1 / (2 * Real.pi)) *
          (∫ θ in -Real.pi..Real.pi,
            ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - ((n - m : ℕ) : ℂ)))
              ∂adellProdMeasure m q).re) := by
  have hc := congrArg Complex.re (stirlingSecond_eq_integral_char_complex hm hmn hq)
  have hpi : (1 / (2 * (Real.pi : ℂ))) = (((1 / (2 * Real.pi) : ℝ) : ℂ)) := by
    push_cast
    rfl
  rw [hpi] at hc
  simpa only [Complex.natCast_re, Complex.re_ofReal_mul] using hc

/-- General probability-space version of the characteristic-function integral representation of
$S(n, m)$ for $1 \le m \le n$ and $q \in (0, 1)$. -/
theorem stirlingSecond_eq_integral_char_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    {X : Fin m → Ω → ℕ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ j : Fin m, HasLaw (X j) (geomFailMeasure (adellQ q m j)) P) :
    (n.stirlingSecond m : ℝ) =
      ((m : ℝ) ^ n / (q ^ (n - m) * ∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ)))) *
        ((1 / (2 * Real.pi)) *
          (∫ θ in -Real.pi..Real.pi,
            ∫ ω, Complex.exp
              (Complex.I * (θ : ℂ) * (((∑ j : Fin m, X j ω : ℕ) : ℂ) - ((n - m : ℕ) : ℂ)))
              ∂P).re) := by
  have hpi := hasLaw_geomProdMeasure_of_iIndepFun hX_ind hX_law
  rw [← adellProdMeasure_def] at hpi
  have hinner (θ : ℝ) :
      ∫ ω, Complex.exp
          (Complex.I * (θ : ℂ) * (((∑ j : Fin m, X j ω : ℕ) : ℂ) - ((n - m : ℕ) : ℂ))) ∂P =
        ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - ((n - m : ℕ) : ℂ)))
          ∂adellProdMeasure m q := by
    have heq := hpi.integral_comp
      (f := fun y : Fin m → ℕ ↦
        Complex.exp (Complex.I * (θ : ℂ) * ((geomSum y : ℂ) - ((n - m : ℕ) : ℂ))))
      Measurable.of_discrete.aestronglyMeasurable
    simpa only [Function.comp_def, geomSum_def] using heq
  simp_rw [hinner]
  exact stirlingSecond_eq_integral_char hm hmn hq

/-- Discrete Fourier inversion for an $\mathbb{N}$-valued random variable on any probability
space:
$$\frac{1}{2\pi} \int_{-\pi}^{\pi} \mathbb{E}\!\left[e^{i \theta (Y - N)}\right] \,\mathrm{d}\theta
  = \mathbb{P}(Y = N).$$ -/
theorem fourier_inversion_nat_eq_probReal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℕ} (hY : AEMeasurable Y μ) (N : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in -Real.pi..Real.pi,
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((Y ω : ℂ) - (N : ℂ))) ∂μ =
      ((μ.real {ω | Y ω = N} : ℝ) : ℂ) := by
  let Y' : Ω → ℕ := hY.mk Y
  have hY'_meas : Measurable Y' := hY.measurable_mk
  have hY_ae : Y =ᵐ[μ] Y' := hY.ae_eq_mk
  have hint_prod :
      Integrable (Function.uncurry fun (θ : ℝ) (ω : Ω) ↦
          Complex.exp (Complex.I * (θ : ℂ) * ((Y' ω : ℂ) - (N : ℂ))))
        ((volume.restrict (Set.uIoc (-Real.pi) Real.pi)).prod μ) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (-Real.pi) Real.pi)) :=
      ⟨by simp⟩
    have hmeas : Measurable (Function.uncurry fun (θ : ℝ) (ω : Ω) ↦
        Complex.exp (Complex.I * (θ : ℂ) * ((Y' ω : ℂ) - (N : ℂ)))) := by
      change Measurable (fun p : ℝ × Ω ↦
        Complex.exp (Complex.I * (p.1 : ℂ) * ((Y' p.2 : ℂ) - (N : ℂ))))
      exact (Complex.continuous_exp.measurable.comp
        ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst)).mul
          ((measurable_from_top.comp (hY'_meas.comp measurable_snd)).sub measurable_const)))
    refine (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have harg : Complex.I * (p.1 : ℂ) * ((Y' p.2 : ℂ) - (N : ℂ)) =
        Complex.I * ((p.1 * ((Y' p.2 : ℝ) - (N : ℝ)) : ℝ) : ℂ) := by
      push_cast
      ring
    dsimp only [Function.uncurry]
    rw [harg, Complex.norm_exp_I_mul_ofReal]
  have h_ae_inner (θ : ℝ) :
      (∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((Y ω : ℂ) - (N : ℂ))) ∂μ) =
        ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((Y' ω : ℂ) - (N : ℂ))) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hY_ae] with ω hω
    rw [hω]
  have hswap :
      (∫ θ in -Real.pi..Real.pi,
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((Y ω : ℂ) - (N : ℂ))) ∂μ) =
        ∫ ω, (∫ θ in -Real.pi..Real.pi,
          Complex.exp (Complex.I * (θ : ℂ) * ((Y' ω : ℂ) - (N : ℂ)))) ∂μ := by
    simp_rw [h_ae_inner]
    exact intervalIntegral_integral_swap hint_prod
  have h_eval (ω : Ω) :
      (∫ θ in -Real.pi..Real.pi,
          Complex.exp (Complex.I * (θ : ℂ) * ((Y' ω : ℂ) - (N : ℂ)))) =
        Set.indicator {ω' : Ω | Y' ω' = N} (fun _ ↦ 2 * (Real.pi : ℂ)) ω := by
    have hfun :
        (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ) * ((Y' ω : ℂ) - (N : ℂ)))) =
          fun θ : ℝ ↦
            Complex.exp (((((Y' ω : ℤ) - (N : ℤ) : ℤ) : ℂ)) * (θ : ℂ) * Complex.I) := by
      ext θ
      congr 1
      push_cast
      ring
    rw [hfun, TauCeti.integral_cexp_intCast_mul_mul_I]
    split_ifs with hsub
    · have hYN : Y' ω = N := by omega
      rw [Set.indicator_of_mem (by simpa only [Set.mem_ofPred_eq] using hYN)]
    · have hYN : Y' ω ≠ N := by omega
      rw [Set.indicator_of_notMem (by simpa only [Set.mem_ofPred_eq] using hYN)]
  have h_set_eq : μ.real {ω | Y ω = N} = μ.real {ω | Y' ω = N} := by
    refine measureReal_congr ?_
    filter_upwards [hY_ae] with ω hω
    simp [hω]
  have hs_meas : MeasurableSet {ω' : Ω | Y' ω' = N} := hY'_meas (measurableSet_singleton N)
  have h_ind_int :
      (∫ ω, Set.indicator {ω' : Ω | Y' ω' = N} (fun _ ↦ 2 * (Real.pi : ℂ)) ω ∂μ) =
        ((μ.real {ω | Y' ω = N} : ℝ) : ℂ) * (2 * (Real.pi : ℂ)) := by
    rw [integral_indicator hs_meas, setIntegral_const, Complex.real_smul]
  have hpi_ne : (2 : ℂ) * (Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  rw [hswap]
  simp_rw [h_eval]
  rw [h_ind_int, h_set_eq]
  field_simp [hpi_ne]

/-- Fourier inversion specialized to `geomSum` under `adellProdMeasure m q`. -/
theorem integral_char_adellProdMeasure_eq_probReal {m : ℕ} {q : ℝ} (N : ℕ) :
    (1 / (2 * (Real.pi : ℂ))) *
        ∫ θ in -Real.pi..Real.pi,
          ∫ ω, Complex.exp (Complex.I * (θ : ℂ) * ((geomSum ω : ℂ) - (N : ℂ)))
            ∂adellProdMeasure m q =
      (((adellProdMeasure m q).real {ω | geomSum ω = N} : ℝ) : ℂ) :=
  fourier_inversion_nat_eq_probReal (aemeasurable_geomSum m (adellProdMeasure m q)) N

private lemma prod_fin_succ_eq_factorial (k : ℕ) :
    (∏ j : Fin k, ((j : ℕ) + 1)) = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.val_last, Nat.factorial_succ, mul_comm, ← ih]
    simp [Fin.val_castSucc]

private lemma prod_sub_succ_eq_factorial (k : ℕ) :
    (∏ j : Fin k, ((k + 1 : ℝ) - ((j : ℕ) + 1 : ℝ))) = (k.factorial : ℝ) := by
  have hcast :
      (∏ j : Fin k, ((k + 1 : ℝ) - ((j : ℕ) + 1 : ℝ))) =
        ((∏ j : Fin k, (k - (j : ℕ)) : ℕ) : ℝ) := by
    push_cast
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) ≤ k := j.isLt.le
    rw [Nat.cast_sub hj]
    ring
  have hrev :
      (∏ j : Fin k, (k - (j : ℕ))) = ∏ j : Fin k, ((j : ℕ) + 1) := by
    have h1 : (∏ j : Fin k, (k - (j : ℕ))) = ∏ j : Fin k, ((Fin.revPerm j : ℕ) + 1) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change k - (j : ℕ) = (Fin.rev j : ℕ) + 1
      simp only [Fin.rev]
      have hj : (j : ℕ) < k := j.isLt
      omega
    exact h1.trans (Equiv.prod_comp Fin.revPerm (fun j : Fin k ↦ (j : ℕ) + 1))
  rw [hcast, hrev, prod_fin_succ_eq_factorial]

/-- Decomposition of the point mass $\mathbb{P}(W_m(q) = N)$ in terms of the cumulative mass
$\mathbb{P}(V_{m-1} \le N)$ for $m \ge 2$ and $q \in (0, 1)$. -/
theorem adellProdMeasure_real_geomSum_eq_adellVProdMeasure {m : ℕ} (hm : 2 ≤ m) {q : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (N : ℕ) :
    (adellProdMeasure m q).real {ω | geomSum ω = N} =
      ((q ^ N / (m.factorial : ℝ)) * ∏ j : Fin m, ((m : ℝ) - q * ((j : ℕ) + 1 : ℝ))) *
        (adellVProdMeasure m).real {ω | geomSum ω ≤ N} := by
  rcases m with _ | m'
  · omega
  have hq_ico : q ∈ Set.Ico (0 : ℝ) 1 := ⟨hq.1.le, hq.2⟩
  have hq_pos : 0 < q := hq.1
  have hq_inv_pos : 0 < q⁻¹ := inv_pos.2 hq_pos
  let qs' : Fin m' → ℝ := fun j ↦ q * adellVQ (m' + 1) j
  have hqs'_ico : ∀ j : Fin m', qs' j ∈ Set.Ico (0 : ℝ) 1 := fun j ↦ by
    have hv := adellVQ_mem_Ioo (m' + 1) j
    exact ⟨mul_nonneg hq.1.le hv.1.le,
      (mul_le_mul_of_nonneg_left hv.2.le hq.1.le).trans_lt (by simpa using hq.2)⟩
  have h_inv_lt : ∀ j : Fin m', q⁻¹ * qs' j < 1 := fun j ↦ by
    dsimp only [qs']
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
    exact (adellVQ_mem_Ioo (m' + 1) j).2
  let e : (Fin (m' + 1) → ℕ) ≃ᵐ ℕ × (Fin m' → ℕ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) ↦ ℕ) (Fin.last m')
  have hmp :
      MeasurePreserving e.symm ((geomFailMeasure q).prod (geomProdMeasure qs'))
        (adellProdMeasure (m' + 1) q) := by
    have h0 := (measurePreserving_piFinSuccAbove
      (fun j ↦ geomFailMeasure (adellQ q (m' + 1) j)) (Fin.last m')).symm
    have hadell_last : adellQ q (m' + 1) (Fin.last m') = q := adellQ_last q (Nat.succ_pos m')
    have hadell_succAbove (j : Fin m') :
        adellQ q (m' + 1) ((Fin.last m').succAbove j) = qs' j := by
      dsimp only [qs']
      rw [Fin.succAbove_last, adellQ_def, adellVQ_def, Fin.val_castSucc]
    simp_rw [hadell_last, hadell_succAbove] at h0
    simpa only [adellProdMeasure_def, geomProdMeasure_def] using h0
  have hsum_snoc (k : ℕ) (ω : Fin m' → ℕ) :
      geomSum (e.symm (k, ω)) = k + geomSum ω := by
    rw [geomSum_def, geomSum_def, (Fin.last m').sum_univ_succAbove]
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hev_pre :
      e.symm ⁻¹' {ω : Fin (m' + 1) → ℕ | geomSum ω = N} =
        {p : ℕ × (Fin m' → ℕ) | p.1 + geomSum p.2 = N} := by
    ext ⟨k, ω⟩
    simp [hsum_snoc]
  have h_prob_prod :
      (adellProdMeasure (m' + 1) q).real {ω | geomSum ω = N} =
        ((geomFailMeasure q).prod (geomProdMeasure qs')).real
          {p : ℕ × (Fin m' → ℕ) | p.1 + geomSum p.2 = N} := by
    rw [← hmp.map_eq, map_measureReal_apply e.symm.measurable (MeasurableSet.of_discrete),
      hev_pre]
  have h_ind_eq :
      ((geomFailMeasure q).prod (geomProdMeasure qs')).real
          {p : ℕ × (Fin m' → ℕ) | p.1 + geomSum p.2 = N} =
        ∫ p : ℕ × (Fin m' → ℕ),
          Set.indicator {p' : ℕ × (Fin m' → ℕ) | p'.1 + geomSum p'.2 = N} (fun _ ↦ (1 : ℝ)) p
          ∂((geomFailMeasure q).prod (geomProdMeasure qs')) := by
    rw [integral_indicator (MeasurableSet.of_discrete), setIntegral_const, smul_eq_mul, mul_one]
  have hint_prod :
      Integrable (fun p : ℕ × (Fin m' → ℕ) ↦
          Set.indicator {p' : ℕ × (Fin m' → ℕ) | p'.1 + geomSum p'.2 = N} (fun _ ↦ (1 : ℝ)) p)
        ((geomFailMeasure q).prod (geomProdMeasure qs')) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.of_discrete.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p ∈ {p' : ℕ × (Fin m' → ℕ) | p'.1 + geomSum p'.2 = N}
    · simp [hp]
    · simp [hp]
  have h_inner (ω : Fin m' → ℕ) :
      (∫ k : ℕ,
          Set.indicator {p' : ℕ × (Fin m' → ℕ) | p'.1 + geomSum p'.2 = N} (fun _ ↦ (1 : ℝ))
            (k, ω)
          ∂geomFailMeasure q) =
        ((1 - q) * q ^ N) * (q⁻¹ ^ geomSum ω * if geomSum ω ≤ N then (1 : ℝ) else 0) := by
    by_cases hle : geomSum ω ≤ N
    · have h_ind_k :
          (fun k : ℕ ↦
            Set.indicator {p' : ℕ × (Fin m' → ℕ) | p'.1 + geomSum p'.2 = N} (fun _ ↦ (1 : ℝ))
              (k, ω)) =
            Set.indicator ({N - geomSum ω} : Set ℕ) (fun _ ↦ (1 : ℝ)) := by
        ext k
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (by omega)
        · exfalso; exact h1 (by omega)
        · rfl
      rw [h_ind_k, integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul,
        mul_one, geomFailMeasure_real_singleton hq_ico]
      simp only [hle, ↓reduceIte, mul_one]
      have hpow_sub : q ^ (N - geomSum ω) = q ^ N * q⁻¹ ^ geomSum ω := by
        rw [← mul_right_inj' (pow_ne_zero (geomSum ω) hq_pos.ne')]
        calc
          q ^ geomSum ω * q ^ (N - geomSum ω) = q ^ (geomSum ω + (N - geomSum ω)) := by
            rw [← pow_add]
          _ = q ^ N := by rw [Nat.add_sub_of_le hle]
          _ = q ^ geomSum ω * (q ^ N * q⁻¹ ^ geomSum ω) := by
            rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow, mul_one]
      rw [hpow_sub]
      ring
    · have h_ind_k :
          (fun k : ℕ ↦
            Set.indicator {p' : ℕ × (Fin m' → ℕ) | p'.1 + geomSum p'.2 = N} (fun _ ↦ (1 : ℝ))
              (k, ω)) = fun _ ↦ (0 : ℝ) := by
        ext k
        have hne : k + geomSum ω ≠ N := by omega
        simp [hne]
      rw [h_ind_k, integral_zero]
      simp only [hle, ↓reduceIte, mul_zero]
  let f : ℕ → ℝ := fun k ↦ if k ≤ N then (1 : ℝ) else 0
  have hf_bd : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C := ⟨1, fun k ↦ by dsimp only [f]; split_ifs <;> norm_num⟩
  have h_tilted := integral_pow_mul_geomSum hqs'_ico hq_inv_pos h_inv_lt hf_bd
  have h_qs_mul : (fun j : Fin m' ↦ q⁻¹ * qs' j) = adellVQ (m' + 1) := by
    ext j
    dsimp only [qs']
    rw [← mul_assoc, inv_mul_cancel₀ hq_pos.ne', one_mul]
  rw [h_qs_mul] at h_tilted
  have h_rhs_prob :
      (∫ ω : Fin m' → ℕ, f (geomSum ω) ∂geomProdMeasure (adellVQ (m' + 1))) =
        (adellVProdMeasure (m' + 1)).real {ω | geomSum ω ≤ N} := by
    have hfun : (fun ω : Fin m' → ℕ ↦ f (geomSum ω)) =
        Set.indicator {ω : Fin m' → ℕ | geomSum ω ≤ N} (fun _ ↦ (1 : ℝ)) := by
      ext ω
      simp [f, Set.indicator_apply]
    have hs_meas : MeasurableSet {ω : Fin m' → ℕ | geomSum ω ≤ N} := MeasurableSet.of_discrete
    rw [hfun, ← adellVProdMeasure_def, integral_indicator hs_meas,
      setIntegral_const, smul_eq_mul, mul_one]
    rfl
  have h_pow_eval :
      (∫ ω : Fin m' → ℕ, q⁻¹ ^ geomSum ω ∂geomProdMeasure qs') =
        (∏ j : Fin m', ((m' + 1 : ℝ) - q * ((j : ℕ) + 1 : ℝ))) / (m'.factorial : ℝ) := by
    have hq_inv_lt : ∀ j : Fin m', qs' j * |q⁻¹| < 1 := fun j ↦ by
      rw [abs_of_pos hq_inv_pos, mul_comm]
      exact h_inv_lt j
    rw [integral_pow_real_geomSum hqs'_ico hq_inv_lt]
    have hm1_ne : ((m' : ℝ) + 1) ≠ 0 := by positivity
    have hterm (j : Fin m') :
        (1 - qs' j) / (1 - qs' j * q⁻¹) =
          ((m' + 1 : ℝ) - q * ((j : ℕ) + 1 : ℝ)) / ((m' + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) := by
      dsimp only [qs']
      rw [adellVQ_def]
      have hdiv_ne : ((m' + 1 : ℝ) - ((j : ℕ) + 1 : ℝ)) ≠ 0 := by
        have hj : ((j : ℕ) + 1 : ℝ) < m' + 1 := by exact_mod_cast Nat.succ_lt_succ j.isLt
        linarith
      push_cast
      field_simp [hq_pos.ne', hm1_ne, hdiv_ne]
    simp_rw [hterm, Finset.prod_div_distrib, prod_sub_succ_eq_factorial]
  have hprod_succ :
      (∏ j : Fin (m' + 1), (((m' + 1 : ℕ) : ℝ) - q * ((j : ℕ) + 1 : ℝ))) =
        (∏ j : Fin m', ((m' + 1 : ℝ) - q * ((j : ℕ) + 1 : ℝ))) * ((m' + 1 : ℝ) * (1 - q)) := by
    rw [Fin.prod_univ_castSucc, Fin.val_last]
    push_cast
    simp only [Fin.val_castSucc]
    congr 1
    ring
  rw [h_prob_prod, h_ind_eq, integral_prod_symm _ hint_prod]
  simp_rw [h_inner]
  rw [integral_const_mul, h_tilted, h_rhs_prob, h_pow_eval, hprod_succ, Nat.factorial_succ]
  push_cast
  have hm1_ne : ((m' : ℝ) + 1) ≠ 0 := by positivity
  have hfac_ne : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m')
  field_simp [hm1_ne, hfac_ne]

/-- Third probabilistic representation: for $2 \le m \le n$,
$$S(n, m) = \frac{m^n}{m!} \mathbb{P}\!\left(
  X(1/m) + \cdots + X((m-1)/m) \le n - m\right).$$ -/
theorem stirlingSecond_eq_prob_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    (n.stirlingSecond m : ℝ) =
      ((m : ℝ) ^ n / (m.factorial : ℝ)) * (adellVProdMeasure m).real {ω | geomSum ω ≤ n - m} := by
  have hm1 : 1 ≤ m := by omega
  have hq : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h2 := stirlingSecond_eq_integral_char_complex hm1 hmn hq
  rw [integral_char_adellProdMeasure_eq_probReal (n - m)] at h2
  have h2r :
      (n.stirlingSecond m : ℝ) =
        ((m : ℝ) ^ n /
          ((1 / 2 : ℝ) ^ (n - m) * ∏ j : Fin m, ((m : ℝ) - (1 / 2 : ℝ) * ((j : ℕ) + 1 : ℝ)))) *
          (adellProdMeasure m (1 / 2)).real {ω | geomSum ω = n - m} := by
    have hcast :
        ((n.stirlingSecond m : ℝ) : ℂ) =
          ((((m : ℝ) ^ n /
            ((1 / 2 : ℝ) ^ (n - m) *
              ∏ j : Fin m, ((m : ℝ) - (1 / 2 : ℝ) * ((j : ℕ) + 1 : ℝ)))) *
            (adellProdMeasure m (1 / 2)).real {ω | geomSum ω = n - m} : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_natCast, Complex.ofReal_mul] using h2
    exact Complex.ofReal_inj.1 hcast
  rw [h2r, adellProdMeasure_real_geomSum_eq_adellVProdMeasure hm hq (n - m)]
  have hprod_ne : (∏ j : Fin m, ((m : ℝ) - (1 / 2 : ℝ) * ((j : ℕ) + 1 : ℝ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun j _ ↦ ?_
    have hj_le : ((j : ℕ) + 1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hlt : (1 / 2 : ℝ) * ((j : ℕ) + 1 : ℝ) < m := by linarith
    exact sub_ne_zero.2 hlt.ne'
  have hpow_ne : ((1 / 2 : ℝ) ^ (n - m)) ≠ 0 := by positivity
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  let A : ℝ := (1 / 2 : ℝ) ^ (n - m)
  let P : ℝ := ∏ j : Fin m, ((m : ℝ) - (1 / 2 : ℝ) * ((j : ℕ) + 1 : ℝ))
  change ((m : ℝ) ^ n / (A * P)) * ((A / (m.factorial : ℝ) * P) *
      (adellVProdMeasure m).real {ω | geomSum ω ≤ n - m}) =
    ((m : ℝ) ^ n / (m.factorial : ℝ)) * (adellVProdMeasure m).real {ω | geomSum ω ≤ n - m}
  have hA : A ≠ 0 := hpow_ne
  have hP : P ≠ 0 := hprod_ne
  field_simp [hA, hP, hfac_ne]

/-- General probability-space version of the third probabilistic representation of $S(n, m)$ for
$2 \le m \le n$. -/
theorem stirlingSecond_eq_prob_le_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) {V : Fin (m - 1) → Ω → ℕ} (hV_ind : iIndepFun V P)
    (hV_law : ∀ j : Fin (m - 1), HasLaw (V j) (geomFailMeasure (adellVQ m j)) P) :
    (n.stirlingSecond m : ℝ) =
      ((m : ℝ) ^ n / (m.factorial : ℝ)) *
        P.real {ω | ∑ j : Fin (m - 1), V j ω ≤ n - m} := by
  have hpi := hasLaw_geomProdMeasure_of_iIndepFun hV_ind hV_law
  rw [← adellVProdMeasure_def] at hpi
  have h_prob :
      P.real {ω | ∑ j : Fin (m - 1), V j ω ≤ n - m} =
        (adellVProdMeasure m).real {ω | geomSum ω ≤ n - m} := by
    have heq := hpi.measureReal_eq (p := fun y : Fin (m - 1) → ℕ ↦ geomSum y ≤ n - m)
      (MeasurableSet.of_discrete)
    simpa only [geomSum_def] using heq
  rw [h_prob]
  exact stirlingSecond_eq_prob_le hm hmn

end StirlingRepresentations

end

end Papers.arxiv_2407_08246
