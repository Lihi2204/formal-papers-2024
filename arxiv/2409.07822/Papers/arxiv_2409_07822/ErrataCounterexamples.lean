module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Leandros
   Tassiulas, "Over-the-Air Federated Learning via Weighted Aggregation", arXiv:2409.07822 (v1),
   https://arxiv.org/abs/2409.07822. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_07822/README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2409_07822.Convergence
public import Papers.arxiv_2409_07822.Defs
public import Papers.arxiv_2409_07822.EqualizationMSE
public import Papers.arxiv_2409_07822.WeightOptimization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Discrepancies in arXiv:2409.07822v1

Genuine-carrier counterexamples demonstrating each mathematical discrepancy in
`arXiv_WAFeL.tex` (`arXiv:2409.07822v1`) under the paper's
standing assumptions. See `Papers/arxiv_2409_07822/README.md` (`## Formalization Notes`).

## Main declarations

* `erratum_mmse_shrinkage_biased_and_theorem2_false`: Section III.B (`line 354`), Theorem 2
  (`lines 428–442`), and Appendix A (`line 882`) — MMSE equalization at `optEqualizer` produces
  nonzero shrinkage bias and violates Theorem 2's convergence bound without `herr_orth`.
* `erratum_theorem2_zeroMean_err_counterexample`: Appendix A (`lines 880–888`) — unconditional
  zero mean `∫ err = 0` alone is insufficient for Theorem 2 when `err` correlates with `gradF`.
* `erratum_appendixA_variance_split_905_945_false`: Appendix A (`eqs. (905), (945)`) — variance
  splitting fails for `τ ≥ 2` on a genuine 4-point martingale-difference trajectory (both
  equality on `‖w‖²/2` and the `≤` direction on a `1`-smooth bounded-below function).
* `erratum_remark5_scaling_factor_false`: Section IV, Remark 5 (`line 474`).
* `erratum_remark9_zero_mse_minimizer_false`: Section IV, Remark 9 (`lines 487–490`).
* `erratum_theorem3_sign_claims_false`: Section V, Theorem 3 proof (`lines 545–549`).
* `erratum_eq558_rhs_and_remark10_false`: Section V, eq. `(558)` RHS (`lines 558–560`) and
  Remark 10 (`lines 561–563`).
* `erratum_omitted_dual_threshold_term`: Sections V.A–V.B (`eqs. (582), (593), (638), (648)`).
-/

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2409_07822

public section

/-! ### Helper lemmas for smooth functions and concrete probability spaces -/

private lemma hasDerivAt_eq {f : ℝ → ℝ} {d₁ d₂ x : ℝ} (h : HasDerivAt f d₁ x)
    (heq : d₁ = d₂) : HasDerivAt f d₂ x := heq ▸ h

private lemma hasLipschitzGrad_half_norm_sub_sq {s : ℕ} (c : EuclideanSpace ℝ (Fin s)) :
    TauCeti.HasLipschitzGrad 1 (fun w : EuclideanSpace ℝ (Fin s) ↦ ‖w - c‖ ^ 2 / 2)
      (fun w ↦ w - c) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hfd := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c)
    have hshift : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin s) ↦ w - c)
        (ContinuousLinearMap.id ℝ _) x := by
      rw [← sub_zero (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin s)))]
      exact (hasFDerivAt_id x).sub (hasFDerivAt_const (𝕜 := ℝ) c x)
    simpa [Function.comp_def] using HasFDerivAt.comp x hfd hshift
  · rw [one_mul]; exact le_of_eq (by rw [sub_sub_sub_cancel_right])

private lemma hasLipschitzGrad_doubleWell :
    TauCeti.HasLipschitzGrad 1
      (fun w : EuclideanSpace ℝ (Fin 1) ↦
        if |w 0| ≤ 1 then -(w 0) ^ 2 / 2 else (|w 0| - 2) ^ 2 / 2 - 1)
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ ↦
        if w 0 ≤ -1 then w 0 + 2 else if w 0 ≤ 1 then -w 0 else w 0 - 2)) := by
  let g1 : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then -x ^ 2 / 2 else (|x| - 2) ^ 2 / 2 - 1
  let dg1 : ℝ → ℝ := fun x ↦ if x ≤ -1 then x + 2 else if x ≤ 1 then -x else x - 2
  have hg1_deriv : ∀ x : ℝ, HasDerivAt g1 (dg1 x) x := fun x ↦ by
    rcases lt_trichotomy x (-1) with hlt | heq | hgt
    · have hU : g1 =ᶠ[𝓝 x] fun t ↦ (-t - 2) ^ 2 / 2 - 1 := by
        filter_upwards [eventually_lt_nhds hlt] with t ht
        have h1 : ¬ |t| ≤ 1 := by rw [abs_le]; rintro ⟨h1, _⟩; linarith
        have h2 : |t| = -t := abs_of_neg (by linarith)
        simp only [g1, h1, ↓reduceIte]; rw [h2]
      have hd : HasDerivAt (fun t : ℝ ↦ (-t - 2) ^ 2 / 2 - 1) (x + 2) x :=
        hasDerivAt_eq
          (((((hasDerivAt_id x).neg.sub_const 2).pow 2).div_const 2).sub_const 1)
          (by simp; ring)
      simpa [dg1, hlt.le] using hd.congr_of_eventuallyEq hU
    · subst heq
      rw [hasDerivAt_iff_tendsto_slope_left_right]
      have hl : g1 =ᶠ[𝓝[<] (-1 : ℝ)] fun t ↦ (-t - 2) ^ 2 / 2 - 1 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : t < -1)
        have h1 : ¬ |t| ≤ 1 := by rw [abs_le]; rintro ⟨h1, _⟩; linarith
        have h2 : |t| = -t := abs_of_neg (by linarith)
        simp only [g1, h1, ↓reduceIte]; rw [h2]
      have hr : g1 =ᶠ[𝓝[>] (-1 : ℝ)] fun t ↦ -t ^ 2 / 2 := by
        have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[>] (-1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
        filter_upwards [hmem] with t ht
        have h1 : |t| ≤ 1 := abs_le.mpr ⟨ht.1.le, ht.2.le⟩
        simp [g1, h1]
      have hdl : HasDerivAt (fun t : ℝ ↦ (-t - 2) ^ 2 / 2 - 1) 1 (-1) :=
        hasDerivAt_eq
          (((((hasDerivAt_id (-1 : ℝ)).neg.sub_const 2).pow 2).div_const 2).sub_const 1)
          (by norm_num)
      have hdr : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) 1 (-1) :=
        hasDerivAt_eq (((hasDerivAt_id (-1 : ℝ)).pow 2).neg.div_const 2) (by norm_num)
      have htl : Tendsto (slope g1 (-1)) (𝓝[<] (-1)) (𝓝 1) :=
        (hasDerivAt_iff_tendsto_slope_left_right.mp hdl).1.congr' (by
          filter_upwards [hl, self_mem_nhdsWithin] with t ht (hlt : t < -1)
          simp [slope, vsub_eq_sub, ht, show g1 (-1) = (-(-1 : ℝ) - 2) ^ 2 / 2 - 1 by
            simp [g1]; norm_num])
      have htr : Tendsto (slope g1 (-1)) (𝓝[>] (-1)) (𝓝 1) :=
        (hasDerivAt_iff_tendsto_slope_left_right.mp hdr).2.congr' (by
          filter_upwards [hr, self_mem_nhdsWithin] with t ht (hgt : -1 < t)
          simp [slope, vsub_eq_sub, ht, show g1 (-1) = -(-1 : ℝ) ^ 2 / 2 by simp [g1]])
      rw [show dg1 (-1) = 1 by simp [dg1]; norm_num]
      exact ⟨htl, htr⟩
    · rcases lt_trichotomy x 1 with hlt1 | heq1 | hgt1
      · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 x := Ioo_mem_nhds hgt hlt1
        have hU : g1 =ᶠ[𝓝 x] fun t ↦ -t ^ 2 / 2 := by
          filter_upwards [hmem] with t ht
          simp [g1, abs_le.mpr ⟨ht.1.le, ht.2.le⟩]
        have hd : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x :=
          hasDerivAt_eq (((hasDerivAt_id x).pow 2).neg.div_const 2) (by simp; ring)
        have hdg : dg1 x = -x := by simp [dg1, show ¬ x ≤ -1 by linarith, hlt1.le]
        rw [hdg]; exact hd.congr_of_eventuallyEq hU
      · subst heq1
        rw [hasDerivAt_iff_tendsto_slope_left_right]
        have hl : g1 =ᶠ[𝓝[<] (1 : ℝ)] fun t ↦ -t ^ 2 / 2 := by
          have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
          filter_upwards [hmem] with t ht
          simp [g1, abs_le.mpr ⟨ht.1.le, ht.2.le⟩]
        have hr : g1 =ᶠ[𝓝[>] (1 : ℝ)] fun t ↦ (t - 2) ^ 2 / 2 - 1 := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
          have h1 : ¬ |t| ≤ 1 := by rw [abs_le]; rintro ⟨_, h2⟩; linarith
          have h2 : |t| = t := abs_of_pos (by linarith)
          simp only [g1, h1, ↓reduceIte]; rw [h2]
        have hdl : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-1) 1 :=
          hasDerivAt_eq (((hasDerivAt_id (1 : ℝ)).pow 2).neg.div_const 2) (by norm_num)
        have hdr : HasDerivAt (fun t : ℝ ↦ (t - 2) ^ 2 / 2 - 1) (-1) 1 :=
          hasDerivAt_eq
            (((((hasDerivAt_id (1 : ℝ)).sub_const 2).pow 2).div_const 2).sub_const 1)
            (by norm_num)
        have htl : Tendsto (slope g1 1) (𝓝[<] 1) (𝓝 (-1)) :=
          (hasDerivAt_iff_tendsto_slope_left_right.mp hdl).1.congr' (by
            filter_upwards [hl, self_mem_nhdsWithin] with t ht (hlt : t < 1)
            simp [slope, vsub_eq_sub, ht, show g1 1 = -(1 : ℝ) ^ 2 / 2 by simp [g1]])
        have htr : Tendsto (slope g1 1) (𝓝[>] 1) (𝓝 (-1)) :=
          (hasDerivAt_iff_tendsto_slope_left_right.mp hdr).2.congr' (by
            filter_upwards [hr, self_mem_nhdsWithin] with t ht (hgt : 1 < t)
            simp [slope, vsub_eq_sub, ht, show g1 1 = ((1 : ℝ) - 2) ^ 2 / 2 - 1 by
              simp [g1]; norm_num])
        rw [show dg1 1 = -1 by simp [dg1]]
        exact ⟨htl, htr⟩
      · have hU : g1 =ᶠ[𝓝 x] fun t ↦ (t - 2) ^ 2 / 2 - 1 := by
          filter_upwards [eventually_gt_nhds hgt1] with t ht
          have h1 : ¬ |t| ≤ 1 := by rw [abs_le]; rintro ⟨_, h2⟩; linarith
          have h2 : |t| = t := abs_of_pos (by linarith)
          simp only [g1, h1, ↓reduceIte]; rw [h2]
        have hd : HasDerivAt (fun t : ℝ ↦ (t - 2) ^ 2 / 2 - 1) (x - 2) x :=
          hasDerivAt_eq
            (((((hasDerivAt_id x).sub_const 2).pow 2).div_const 2).sub_const 1)
            (by simp)
        have hdg : dg1 x = x - 2 := by
          simp [dg1, show ¬ x ≤ -1 by linarith, show ¬ x ≤ 1 by linarith]
        rw [hdg]; exact hd.congr_of_eventuallyEq hU
  have hdg_lip : ∀ x y : ℝ, |dg1 x - dg1 y| ≤ |x - y| := fun x y ↦ by
    rcases abs_cases (x - y) with ⟨hxy, _⟩ | ⟨hxy, _⟩ <;>
      rw [hxy, abs_le] <;> dsimp [dg1] <;> split_ifs <;> constructor <;> linarith
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hproj := ContinuousLinearMap.hasFDerivAt
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0) (x := w)
    have hcomp := (hg1_deriv (w 0)).hasFDerivAt.comp w hproj
    have hlin : ContinuousLinearMap.toSpanSingleton ℝ (dg1 (w 0)) ∘SL
        EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0 =
        innerSL ℝ (WithLp.toLp 2 (fun _ ↦ dg1 (w 0))) := by
      ext v; simp [PiLp.inner_apply, mul_comm]
    exact hlin ▸ hcomp
  · rw [one_mul, show (WithLp.toLp 2 (fun _ ↦ dg1 (x 0)) -
        WithLp.toLp 2 (fun _ ↦ dg1 (y 0))) =
        WithLp.toLp 2 (fun _ ↦ dg1 (x 0) - dg1 (y 0)) from rfl]
    have h1 : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ dg1 (x 0) - dg1 (y 0))‖ =
        |dg1 (x 0) - dg1 (y 0)| := by
      rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
    have h2 : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
    exact h1 ▸ (hdg_lip (x 0) (y 0)).trans h2

/-! ### Erratum 1 & 2: MMSE shrinkage bias and failure of Theorem 2 without `herr_orth` -/

private abbrev Err1Ω := Fin 5 → Fin 4 → Bool

private noncomputable def err1Mu : Measure Err1Ω := (2 ^ 20 : ℝ≥0∞)⁻¹ • Measure.count

private def err1Bit (b : Bool) : ℝ := if b then 1 else -1

private lemma err1Bit_sq (b : Bool) : err1Bit b ^ 2 = 1 := by cases b <;> simp [err1Bit]

private lemma err1Bit_abs (b : Bool) : |err1Bit b| = 1 := by cases b <;> simp [err1Bit]

private def err1Split (t : Fin 5) :
    Err1Ω ≃ (Fin 4 → Bool) × ({r : Fin 5 // r ≠ t} → Fin 4 → Bool) where
  toFun ω := (ω t, fun r ↦ ω r.1)
  invFun p r := if h : r = t then p.1 else p.2 ⟨r, h⟩
  left_inv ω := by
    ext r i; dsimp
    by_cases h : r = t
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨c, rest⟩; ext1
    · simp
    · ext r i; simp [r.2]

private lemma isProbabilityMeasure_err1Mu : IsProbabilityMeasure err1Mu := by
  refine ⟨?_⟩
  rw [err1Mu, smul_apply, smul_eq_mul, Measure.count_apply_finite _ (Set.toFinite _),
    Set.Finite.toFinset_univ, Finset.card_univ]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [show (((2 ^ 4 : ℕ) ^ 5 : ℕ) : ℝ≥0∞) = 2 ^ 20 by norm_num]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma err1_indep_split (t : Fin 5) :
    IndepFun (fun ω ↦ (err1Split t ω).2) (fun ω ↦ (err1Split t ω).1) err1Mu := by
  let _ : IsProbabilityMeasure err1Mu := isProbabilityMeasure_err1Mu
  rw [indepFun_iff_measure_inter_preimage_eq_mul]; intro s u _ _
  let sF := s.toFinite.toFinset; let uF := u.toFinite.toFinset
  have hpre : ∀ U : Finset ((Fin 4 → Bool) × ({r : Fin 5 // r ≠ t} → Fin 4 → Bool)),
      Measure.count (err1Split t ⁻¹' (U : Set _)) = U.card := fun U ↦ by
    rw [show err1Split t ⁻¹' (U : Set _) = ↑(U.map (err1Split t).symm.toEmbedding) by
        ext x; simp,
      Measure.count_apply_finset, Finset.card_map]
  rw [err1Mu, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    show (fun ω ↦ (err1Split t ω).2) ⁻¹' s ∩ (fun ω ↦ (err1Split t ω).1) ⁻¹' u =
        err1Split t ⁻¹' ↑(uF ×ˢ sF) by ext x; simp [sF, uF, and_comm],
    show (fun ω ↦ (err1Split t ω).2) ⁻¹' s =
        err1Split t ⁻¹' ↑((Finset.univ : Finset (Fin 4 → Bool)) ×ˢ sF) by ext x; simp [sF],
    show (fun ω ↦ (err1Split t ω).1) ⁻¹' u =
        err1Split t ⁻¹' ↑(uF ×ˢ (Finset.univ : Finset ({r : Fin 5 // r ≠ t} → Fin 4 → Bool))) by
      ext x; simp [uF],
    hpre, hpre, hpre]
  simp only [Finset.card_product, Finset.card_univ, Nat.cast_mul]
  have hcard :
      (Fintype.card (Fin 4 → Bool) : ℝ≥0∞) *
        Fintype.card ({r : Fin 5 // r ≠ t} → Fin 4 → Bool) = 2 ^ 20 := by
    have hNat : Fintype.card (Fin 4 → Bool) *
        Fintype.card ({r : Fin 5 // r ≠ t} → Fin 4 → Bool) = 2 ^ 20 := by
      rw [← Fintype.card_prod, Fintype.card_congr (err1Split t).symm]
      simp [Err1Ω]
    exact_mod_cast hNat
  rw [show (2 ^ 20 : ℝ≥0∞)⁻¹ * ((uF.card : ℝ≥0∞) * sF.card) =
      (2 ^ 20 : ℝ≥0∞)⁻¹ * (2 ^ 20 : ℝ≥0∞)⁻¹ *
        ((2 ^ 20 : ℝ≥0∞) * ((uF.card : ℝ≥0∞) * sF.card)) by
    rw [mul_assoc (2 ^ 20 : ℝ≥0∞)⁻¹ _ _, ← mul_assoc (2 ^ 20 : ℝ≥0∞)⁻¹ (2 ^ 20 : ℝ≥0∞) _,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul], ← hcard]
  ring

private lemma err1_integral_split_mul (t : Fin 5)
    (f : ({r : Fin 5 // r ≠ t} → Fin 4 → Bool) → ℝ) (g : (Fin 4 → Bool) → ℝ) :
    ∫ ω, f (err1Split t ω).2 * g (err1Split t ω).1 ∂err1Mu =
      (∫ ω, f (err1Split t ω).2 ∂err1Mu) * ((16 : ℝ)⁻¹ * ∑ c : Fin 4 → Bool, g c) := by
  have hsum : ∀ F : (Fin 4 → Bool) × ({r : Fin 5 // r ≠ t} → Fin 4 → Bool) → ℝ,
      ∑ ω : Err1Ω, F (err1Split t ω) =
        ∑ c : Fin 4 → Bool, ∑ rest : {r : Fin 5 // r ≠ t} → Fin 4 → Bool, F (c, rest) :=
    fun F ↦ (Fintype.sum_equiv (err1Split t) (fun ω ↦ F (err1Split t ω)) F fun _ ↦ rfl).trans
      (Fintype.sum_prod_type F)
  have hL : ∫ ω, f (err1Split t ω).2 * g (err1Split t ω).1 ∂err1Mu =
      (2 ^ 20 : ℝ)⁻¹ *
        ((∑ rest : {r : Fin 5 // r ≠ t} → Fin 4 → Bool, f rest) *
          (∑ c : Fin 4 → Bool, g c)) := by
    rw [err1Mu, integral_smul_measure, integral_count, smul_eq_mul,
      show ENNReal.toReal (2 ^ 20 : ℝ≥0∞)⁻¹ = (2 ^ 20 : ℝ)⁻¹ by norm_num]
    congr 1
    rw [hsum (fun p ↦ f p.2 * g p.1)]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hR : ∫ ω, f (err1Split t ω).2 ∂err1Mu =
      (2 ^ 20 : ℝ)⁻¹ * (16 * ∑ rest : {r : Fin 5 // r ≠ t} → Fin 4 → Bool, f rest) := by
    rw [err1Mu, integral_smul_measure, integral_count, smul_eq_mul,
      show ENNReal.toReal (2 ^ 20 : ℝ≥0∞)⁻¹ = (2 ^ 20 : ℝ)⁻¹ by norm_num]
    congr 1
    rw [hsum (fun p ↦ f p.2)]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  rw [hL, hR]; ring

private def err1Flip4 (j : Fin 4) (c : Fin 4 → Bool) : Fin 4 → Bool :=
  fun i ↦ if i = j then !(c j) else c i

private lemma err1_sum_flip4 (j : Fin 4) {g : (Fin 4 → Bool) → ℝ}
    (hg : ∀ c, g (err1Flip4 j c) = -g c) : ∑ c : Fin 4 → Bool, g c = 0 := by
  have hinv : Function.Involutive (err1Flip4 j) := fun c ↦ by
    ext i; by_cases h : i = j <;> simp [err1Flip4, h]
  have hs := Equiv.sum_comp hinv.toPerm g
  simp only [Function.Involutive.coe_toPerm, hg, Finset.sum_neg_distrib] at hs
  linarith

private lemma err1_sum_bit (j : Fin 4) : ∑ c : Fin 4 → Bool, err1Bit (c j) = 0 :=
  err1_sum_flip4 j fun c ↦ by
    have hfl : err1Flip4 j c j = !(c j) := by simp [err1Flip4]
    rw [hfl]; cases c j <;> simp [err1Bit]

private lemma err1_sum_bit_mul {j₁ j₂ : Fin 4} (hne : j₁ ≠ j₂) :
    ∑ c : Fin 4 → Bool, err1Bit (c j₁) * err1Bit (c j₂) = 0 :=
  err1_sum_flip4 j₁ fun c ↦ by
    have h1 : err1Flip4 j₁ c j₁ = !(c j₁) := by simp [err1Flip4]
    have h2 : err1Flip4 j₁ c j₂ = c j₂ := by simp [err1Flip4, hne.symm]
    rw [h1, h2]; cases c j₁ <;> cases c j₂ <;> simp [err1Bit]

private def err1C0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]

private def err1H : Fin 1 → ℂ := ![1 / 4 + Complex.I / 4]

private def err1Alpha : Fin 1 → ℝ := ![1]

private def err1W0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 17, -2 / 17]

private def err1Z (t : ℕ) (ω : Err1Ω) (i : Fin 2) : ℂ :=
  if ht : t < 5 then
    ⟨err1Bit (ω ⟨t, ht⟩ ⟨2 * i.1, by omega⟩), err1Bit (ω ⟨t, ht⟩ ⟨2 * i.1 + 1, by omega⟩)⟩
  else 0

private def err1ZOfC (c : Fin 4 → Bool) (i : Fin 2) : ℂ :=
  ⟨err1Bit (c ⟨2 * i.1, by omega⟩), err1Bit (c ⟨2 * i.1 + 1, by omega⟩)⟩

private lemma err1_gram_inv :
    ((1 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        channelMatrix err1H * (channelMatrix err1H)ᵀ)⁻¹ =
      Matrix.of ![![17 / 18, -1 / 18], ![-1 / 18, 17 / 18]] := by
  have hgram : ((1 : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      channelMatrix err1H * (channelMatrix err1H)ᵀ) =
      Matrix.of ![![17 / 16, 1 / 16], ![1 / 16, 17 / 16]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, err1H] <;> norm_num
  rw [hgram]
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma err1_optEqualizer (σ : ℝ) :
    optEqualizer 1 err1H ![σ] err1Alpha = ![(2 / 9) * σ, (2 / 9) * σ] := by
  rw [optEqualizer_def, err1_gram_inv]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, err1H, err1Alpha, Fin.sum_univ_two] <;> ring

private lemma err1_optMSE (σ : ℝ) :
    optMSE 2 1 err1H ![σ] err1Alpha = (16 / 9) * σ ^ 2 := by
  have hA : (1 : Matrix (Fin 1) (Fin 1) ℝ) +
      (1 : ℝ) • ((channelMatrix err1H)ᵀ * channelMatrix err1H) = Matrix.of ![![9 / 8]] := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, err1H]; norm_num
  have hAinv : (Matrix.of ![![9 / 8]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = Matrix.of ![![8 / 9]] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  rw [optMSE_def, mseMatrix_def, hA, hAinv]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, err1Alpha]; ring

private lemma err1_wLoc_stats {w : EuclideanSpace ℝ (Fin 2)} (hd : |w 0 - w 1| ≤ 2) :
    let wL := localUpdate (1 / 2) (fun _ ↦ w - err1C0) w 1
    sampleMean wL = (w 0 + w 1) / 4 ∧
      sampleVar wL = ((w 0 - w 1 + 4) / 4) ^ 2 ∧
      0 < sampleVar wL ∧
      sampleStd wL = (w 0 - w 1 + 4) / 4 ∧
      normalizeVec wL = WithLp.toLp 2 ![1, -1] := by
  intro wL
  have hwL0 : wL 0 = w 0 / 2 + 1 := by
    simp [wL, localUpdate_succ, localUpdate_zero, err1C0]; ring
  have hwL1 : wL 1 = w 1 / 2 - 1 := by
    simp [wL, localUpdate_succ, localUpdate_zero, err1C0]; ring
  have hmean : sampleMean wL = (w 0 + w 1) / 4 := by
    rw [sampleMean_def, Fin.sum_univ_two, hwL0, hwL1]; ring
  have hvar : sampleVar wL = ((w 0 - w 1 + 4) / 4) ^ 2 := by
    rw [sampleVar_def, Fin.sum_univ_two, hmean, hwL0, hwL1]; ring
  have hpos_d : 0 < (w 0 - w 1 + 4) / 4 := by
    have hab := abs_le.mp hd; linarith
  have hvar_pos : 0 < sampleVar wL := by rw [hvar]; exact sq_pos_of_pos hpos_d
  have hstd : sampleStd wL = (w 0 - w 1 + 4) / 4 := by
    rw [sampleStd_def, hvar, Real.sqrt_sq hpos_d.le]
  have hnorm : normalizeVec wL = WithLp.toLp 2 ![1, -1] := by
    ext i; rw [normalizeVec_apply, hmean, hstd]
    fin_cases i
    · change ((w 0 - w 1 + 4) / 4)⁻¹ * (wL 0 - (w 0 + w 1) / 4) = 1
      rw [hwL0, show w 0 / 2 + 1 - (w 0 + w 1) / 4 = (w 0 - w 1 + 4) / 4 by ring,
        inv_mul_cancel₀ hpos_d.ne']
    · change ((w 0 - w 1 + 4) / 4)⁻¹ * (wL 1 - (w 0 + w 1) / 4) = -1
      rw [hwL1, show w 1 / 2 - 1 - (w 0 + w 1) / 4 = -((w 0 - w 1 + 4) / 4) by ring,
        mul_neg, inv_mul_cancel₀ hpos_d.ne']
  exact ⟨hmean, hvar, hvar_pos, hstd, hnorm⟩

private noncomputable def err1RecStep (w : EuclideanSpace ℝ (Fin 2)) (z' : Fin 2 → ℂ) :
    EuclideanSpace ℝ (Fin 2) :=
  let wL := localUpdate (1 / 2) (fun _ ↦ w - err1C0) w 1
  serverEstimate 1 (optEqualizer 1 err1H ![sampleStd wL] err1Alpha) err1Alpha
    ![sampleMean wL] (rxComplexSignal 1 err1H ![normalizeVec wL] z')

private noncomputable def err1WG : ℕ → Err1Ω → EuclideanSpace ℝ (Fin 2) :=
  Nat.rec (fun _ ↦ err1W0) (fun t wPrev ω ↦ err1RecStep (wPrev ω) (err1Z t ω))

private noncomputable def err1WLoc (t : ℕ) (ω : Err1Ω) : EuclideanSpace ℝ (Fin 2) :=
  localUpdate (1 / 2) (fun _ ↦ err1WG t ω - err1C0) (err1WG t ω) 1

private lemma err1_recStep_eval {w : EuclideanSpace ℝ (Fin 2)} (hd : |w 0 - w 1| ≤ 2)
    (z' : Fin 2 → ℂ) :
    let wL := localUpdate (1 / 2) (fun _ ↦ w - err1C0) w 1
    let σ := (w 0 - w 1 + 4) / 4
    let r₀ := (z' 0).re + (z' 0).im
    let r₁ := (z' 1).re + (z' 1).im
    (err1RecStep w z' - wL) 0 = -(8 / 9) * σ + (2 / 9) * σ * r₀ ∧
      (err1RecStep w z' - wL) 1 = (8 / 9) * σ + (2 / 9) * σ * r₁ ∧
      err1RecStep w z' 0 - err1RecStep w z' 1 = ((w 0 - w 1 + 4) / 18) * (1 + r₀ - r₁) ∧
      ‖err1RecStep w z' - wL‖ ^ 2 =
        σ ^ 2 * ((-8 / 9 + (2 / 9) * r₀) ^ 2 + (8 / 9 + (2 / 9) * r₁) ^ 2) := by
  intro wL σ r₀ r₁
  obtain ⟨hmean, _, _, hstd, hnorm⟩ := err1_wLoc_stats hd
  have hwL0 : wL 0 = w 0 / 2 + 1 := by
    simp [wL, localUpdate_succ, localUpdate_zero, err1C0]; ring
  have hwL1 : wL 1 = w 1 / 2 - 1 := by
    simp [wL, localUpdate_succ, localUpdate_zero, err1C0]; ring
  have hrec0 : err1RecStep w z' 0 =
      (w 0 + w 1) / 4 + (1 / 9) * σ + (2 / 9) * σ * r₀ := by
    dsimp only [err1RecStep]
    rw [serverEstimate_apply, hmean, hstd, err1_optEqualizer, hnorm]
    simp [rxComplexSignal_apply, err1H, err1Alpha, r₀]
    ring
  have hrec1 : err1RecStep w z' 1 =
      (w 0 + w 1) / 4 - (1 / 9) * σ + (2 / 9) * σ * r₁ := by
    dsimp only [err1RecStep]
    rw [serverEstimate_apply, hmean, hstd, err1_optEqualizer, hnorm]
    simp [rxComplexSignal_apply, err1H, err1Alpha, r₁]
    ring
  have hsub0 : (err1RecStep w z' - wL) 0 = -(8 / 9) * σ + (2 / 9) * σ * r₀ := by
    rw [PiLp.sub_apply, hrec0, hwL0]; dsimp only [σ]; ring
  have hsub1 : (err1RecStep w z' - wL) 1 = (8 / 9) * σ + (2 / 9) * σ * r₁ := by
    rw [PiLp.sub_apply, hrec1, hwL1]; dsimp only [σ]; ring
  have hd_eq : err1RecStep w z' 0 - err1RecStep w z' 1 =
      ((w 0 - w 1 + 4) / 18) * (1 + r₀ - r₁) := by
    rw [hrec0, hrec1]; dsimp only [σ]; ring
  have hnorm_sq : ‖err1RecStep w z' - wL‖ ^ 2 =
      σ ^ 2 * ((-8 / 9 + (2 / 9) * r₀) ^ 2 + (8 / 9 + (2 / 9) * r₁) ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, hsub0, hsub1]
    ring
  exact ⟨hsub0, hsub1, hd_eq, hnorm_sq⟩

private lemma err1WG_depend_lt :
    ∀ (t : ℕ) (ω₁ ω₂ : Err1Ω),
      (∀ r : Fin 5, r.1 < t → ω₁ r = ω₂ r) → err1WG t ω₁ = err1WG t ω₂
  | 0, _, _, _ => rfl
  | t + 1, ω₁, ω₂, hω => by
    have hw := err1WG_depend_lt t ω₁ ω₂ fun r hr ↦ hω r (Nat.lt_succ_of_lt hr)
    have hz : err1Z t ω₁ = err1Z t ω₂ := by
      by_cases ht : t < 5
      · ext i; simp only [err1Z, ht, ↓reduceDIte, hω ⟨t, ht⟩ (Nat.lt_succ_self t)]
      · ext i; simp [err1Z, ht]
    change err1RecStep (err1WG t ω₁) (err1Z t ω₁) = err1RecStep (err1WG t ω₂) (err1Z t ω₂)
    rw [hw, hz]

private noncomputable def err1WGRest (t : Fin 5) (rest : {r : Fin 5 // r ≠ t} → Fin 4 → Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  err1WG t.1 ((err1Split t).symm (fun _ ↦ false, rest))

private lemma err1WG_eq_rest (t : Fin 5) (ω : Err1Ω) :
    err1WG t.1 ω = err1WGRest t (err1Split t ω).2 := by
  apply err1WG_depend_lt
  intro r hr
  have hne : r ≠ t := fun heq ↦ by subst heq; exact lt_irrefl _ hr
  simp [err1Split, hne]

private lemma err1_abs_d_le : ∀ (t : ℕ) (ω : Err1Ω), |err1WG t ω 0 - err1WG t ω 1| ≤ 2
  | 0, _ => by simp [err1WG, err1W0]; norm_num
  | t + 1, ω => by
    have hd := err1_abs_d_le t ω
    have hrec := (err1_recStep_eval hd (err1Z t ω)).2.2.1
    change |err1RecStep (err1WG t ω) (err1Z t ω) 0 -
      err1RecStep (err1WG t ω) (err1Z t ω) 1| ≤ 2
    rw [hrec, abs_mul]
    have hσ_abs : |(err1WG t ω 0 - err1WG t ω 1 + 4) / 18| ≤ 1 / 3 := by
      have hab := abs_le.mp hd
      rw [abs_le]; constructor <;> linarith
    have hz_abs : ∀ i : Fin 2, |(err1Z t ω i).re| ≤ 1 ∧ |(err1Z t ω i).im| ≤ 1 := fun i ↦ by
      by_cases ht : t < 5
      · simp only [err1Z, ht, ↓reduceDIte]; exact ⟨(err1Bit_abs _).le, (err1Bit_abs _).le⟩
      · simp [err1Z, ht]
    have hr_abs : |1 + ((err1Z t ω 0).re + (err1Z t ω 0).im) -
        ((err1Z t ω 1).re + (err1Z t ω 1).im)| ≤ 5 := by
      have h0 := hz_abs 0; have h1 := hz_abs 1
      have h_le1 : |1 + ((err1Z t ω 0).re + (err1Z t ω 0).im)| ≤ 3 :=
        (abs_add_le _ _).trans (by
          have := abs_add_le (err1Z t ω 0).re (err1Z t ω 0).im
          rw [abs_one]; linarith [h0.1, h0.2])
      have h_le2 : |(err1Z t ω 1).re + (err1Z t ω 1).im| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith [h1.1, h1.2])
      exact (abs_sub _ _).trans (by linarith)
    exact (mul_le_mul hσ_abs hr_abs (abs_nonneg _) (by norm_num)).trans (by norm_num)

private lemma err1_sum_mse_noise :
    ∑ c : Fin 4 → Bool,
      ((-8 / 9 + (2 / 9) * (err1Bit (c 0) + err1Bit (c 1))) ^ 2 +
        (8 / 9 + (2 / 9) * (err1Bit (c 2) + err1Bit (c 3))) ^ 2) = 16 * (16 / 9) := by
  have hexp : ∀ c : Fin 4 → Bool,
      (-8 / 9 + (2 / 9) * (err1Bit (c 0) + err1Bit (c 1))) ^ 2 +
        (8 / 9 + (2 / 9) * (err1Bit (c 2) + err1Bit (c 3))) ^ 2 =
      (144 / 81 : ℝ) +
        ((-(32 / 81)) * err1Bit (c 0) + (-(32 / 81)) * err1Bit (c 1) +
          (32 / 81) * err1Bit (c 2) + (32 / 81) * err1Bit (c 3) +
          (8 / 81) * (err1Bit (c 0) * err1Bit (c 1)) +
          (8 / 81) * (err1Bit (c 2) * err1Bit (c 3))) := fun c ↦ by
    have h0 := err1Bit_sq (c 0); have h1 := err1Bit_sq (c 1)
    have h2 := err1Bit_sq (c 2); have h3 := err1Bit_sq (c 3)
    ring_nf; linarith
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, err1_sum_bit,
    err1_sum_bit_mul (by decide : (0 : Fin 4) ≠ 1),
    err1_sum_bit_mul (by decide : (2 : Fin 4) ≠ 3), Finset.sum_const, Finset.card_univ]
  simp; norm_num

private lemma err1_sum_d_noise :
    ∑ c : Fin 4 → Bool,
      (1 + (err1Bit (c 0) + err1Bit (c 1)) - (err1Bit (c 2) + err1Bit (c 3))) = 16 := by
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, err1_sum_bit, Finset.sum_const,
    Finset.card_univ]
  simp

private lemma err1_d_int : ∀ t : ℕ, ∫ ω, (err1WG t ω 0 - err1WG t ω 1) ∂err1Mu = 4 / 17
  | 0 => by
    have hpt : ∀ ω : Err1Ω, err1WG 0 ω 0 - err1WG 0 ω 1 = 4 / 17 := fun _ ↦ by
      simp [err1WG, err1W0]; norm_num
    simp_rw [hpt]
    rw [integral_const, Measure.real_def, isProbabilityMeasure_err1Mu.measure_univ]; norm_num
  | t + 1 => by
    let _ : IsProbabilityMeasure err1Mu := isProbabilityMeasure_err1Mu
    by_cases ht : t < 5
    · let tF : Fin 5 := ⟨t, ht⟩
      have hstep (ω : Err1Ω) : err1WG (t + 1) ω 0 - err1WG (t + 1) ω 1 =
          ((err1WGRest tF (err1Split tF ω).2 0 -
              err1WGRest tF (err1Split tF ω).2 1 + 4) / 18) *
            (1 + (err1Bit ((err1Split tF ω).1 0) + err1Bit ((err1Split tF ω).1 1)) -
              (err1Bit ((err1Split tF ω).1 2) + err1Bit ((err1Split tF ω).1 3))) := by
        change err1RecStep (err1WG t ω) (err1Z t ω) 0 -
          err1RecStep (err1WG t ω) (err1Z t ω) 1 = _
        rw [(err1_recStep_eval (err1_abs_d_le t ω) (err1Z t ω)).2.2.1, ← err1WG_eq_rest tF ω]
        simp [err1Z, ht, err1Split, tF]
      simp_rw [hstep]
      rw [err1_integral_split_mul tF
          (fun rest ↦ (err1WGRest tF rest 0 - err1WGRest tF rest 1 + 4) / 18)
          (fun c ↦ 1 + (err1Bit (c 0) + err1Bit (c 1)) - (err1Bit (c 2) + err1Bit (c 3))),
        err1_sum_d_noise]
      have hrest : (fun ω ↦ (err1WGRest tF (err1Split tF ω).2 0 -
          err1WGRest tF (err1Split tF ω).2 1 + 4) / 18) =
          fun ω ↦ (18 : ℝ)⁻¹ * ((err1WG t ω 0 - err1WG t ω 1) + 4) := funext fun ω ↦ by
        rw [← err1WG_eq_rest tF ω]; ring
      rw [hrest, integral_const_mul,
        integral_add (f := fun ω ↦ err1WG t ω 0 - err1WG t ω 1) (g := fun _ ↦ (4 : ℝ))
          Integrable.of_finite Integrable.of_finite,
        integral_const, Measure.real_def, isProbabilityMeasure_err1Mu.measure_univ, err1_d_int t]
      norm_num
    · have hzero (ω : Err1Ω) : err1Z t ω = 0 := by ext i; simp [err1Z, ht]
      have hstep (ω : Err1Ω) : err1WG (t + 1) ω 0 - err1WG (t + 1) ω 1 =
          (18 : ℝ)⁻¹ * ((err1WG t ω 0 - err1WG t ω 1) + 4) := by
        change err1RecStep (err1WG t ω) (err1Z t ω) 0 -
          err1RecStep (err1WG t ω) (err1Z t ω) 1 = _
        rw [(err1_recStep_eval (err1_abs_d_le t ω) (err1Z t ω)).2.2.1, hzero ω]; simp; ring
      simp_rw [hstep]
      rw [integral_const_mul,
        integral_add (f := fun ω ↦ err1WG t ω 0 - err1WG t ω 1) (g := fun _ ↦ (4 : ℝ))
          Integrable.of_finite Integrable.of_finite,
        integral_const, Measure.real_def, isProbabilityMeasure_err1Mu.measure_univ, err1_d_int t]
      norm_num

/-- Counterexample to Section III.B's unconditional unbiasedness claim (`line 354`), Theorem 2
(`lines 428–442`), and Appendix A (`line 882`): on a genuine `5`-round trajectory with strictly
first-quadrant channel `h = ![1 / 4 + i / 4]`, unit-variance i.i.d. AWGN (`σz = 1`, `SNR = 1`),
and actual `optEqualizer`/`serverEstimate` updates, MMSE shrinkage introduces a persistent nonzero
bias (`(∫ ω, wG (t + 1) ω - wLoc t ω ∂μ) 0 = -16 / 17 ≠ 0`), exact roundwise MSE equals
`∫ ω, optMSE 2 1 h ![sampleStd (wLoc t ω)] α ∂μ`, and the trajectory violates Theorem 2's bound
without `herr_orth` (`2360 / 153 > 4096 / 289`). -/
theorem erratum_mmse_shrinkage_biased_and_theorem2_false :
    let Ω := Fin 5 → Fin 4 → Bool
    let μ : Measure Ω := (2 ^ 20 : ℝ≥0∞)⁻¹ • Measure.count
    let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ ‖w - c₀‖ ^ 2 / 2
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun w ↦ w - c₀
    let h : Fin 1 → ℂ := ![1 / 4 + Complex.I / 4]
    let α : Fin 1 → ℝ := ![1]
    let B : Fin 1 → ℕ := ![1]
    let w₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / 17, -2 / 17]
    let z : ℕ → Ω → Fin 2 → ℂ := fun t ω i ↦
      if ht : t < 5 then
        ⟨if ω ⟨t, ht⟩ ⟨2 * i.1, by omega⟩ then 1 else -1,
         if ω ⟨t, ht⟩ ⟨2 * i.1 + 1, by omega⟩ then 1 else -1⟩
      else 0
    let recStep : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℂ) → EuclideanSpace ℝ (Fin 2) :=
      fun w z' ↦
        let wL := localUpdate (1 / 2) (fun _ ↦ gradF w) w 1
        serverEstimate 1 (optEqualizer 1 h ![sampleStd wL] α) α ![sampleMean wL]
          (rxComplexSignal 1 h ![normalizeVec wL] z')
    let wG : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
      Nat.rec (fun _ ↦ w₀) (fun t wPrev ω ↦ recStep (wPrev ω) (z t ω))
    let wLoc : ℕ → Ω → EuclideanSpace ℝ (Fin 2) :=
      fun t ω ↦ localUpdate (1 / 2) (fun _ ↦ gradF (wG t ω)) (wG t ω) 1
    let mse : ℕ → ℝ := fun t ↦ ∫ ω, ‖wG (t + 1) ω - wLoc t ω‖ ^ 2 ∂μ
    IsProbabilityMeasure μ ∧ TauCeti.HasLipschitzGrad 1 F gradF ∧ (∀ w, 0 ≤ F w) ∧
      (0 : ℝ) < 1 / 2 ∧ 1 - (1 : ℝ) * (1 / 2) ≥ 0 ∧ (∀ k : Fin 1, 0 < B k) ∧
      (∀ k : Fin 1, 0 ≤ α k) ∧ ∑ k : Fin 1, α k = 1 ∧
      (∀ k : Fin 1, 0 < (h k).re ∧ 0 < (h k).im) ∧
      (∀ t < 5, ∀ ω, 0 < sampleVar (wLoc t ω)) ∧
      (∀ t < 5, ∀ i : Fin 2, MemLp (fun ω ↦ (z t ω i).re) 2 μ ∧
        MemLp (fun ω ↦ (z t ω i).im) 2 μ ∧
        ∫ ω, (z t ω i).re ∂μ = 0 ∧ ∫ ω, (z t ω i).im ∂μ = 0 ∧
        ∫ ω, (z t ω i).re ^ 2 ∂μ = 1 ∧ ∫ ω, (z t ω i).im ^ 2 ∂μ = 1 ∧
        ∫ ω, (z t ω i).re * (z t ω i).im ∂μ = 0) ∧
      (∀ t < 5, IndepFun (wLoc t) (z t) μ ∧
        IndepFun (fun ω ↦ normalizeVec (wLoc t ω)) (z t) μ) ∧
      (∀ t < 5, ∫ ω, (wG (t + 1) ω - wLoc t ω) ∂μ ≠ 0) ∧
      (∀ t < 5, mse t = ∫ ω, optMSE 2 1 h ![sampleStd (wLoc t ω)] α ∂μ) ∧
      2 * (∫ ω, F (wG 0 ω) ∂μ - 0) / ((1 / 2 : ℝ) * 5) +
        ((1 : ℝ) / ((1 / 2 : ℝ) * 5)) *
          ∑ t ∈ Finset.range 5, wafelErrorTerm 1 (1 / 2) 1 0 B (mse t) α <
        (5 : ℝ)⁻¹ * ∑ t ∈ Finset.range 5, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ := by
  intro Ω μ c₀ F gradF h α B w₀ z recStep wG wLoc mse
  change IsProbabilityMeasure err1Mu ∧ _
  have hprob : IsProbabilityMeasure err1Mu := isProbabilityMeasure_err1Mu
  have hz_mem : ∀ f : Err1Ω → ℝ, (∀ ω, ‖f ω‖ ≤ 1) → MemLp f 2 err1Mu := fun f hf ↦
    MemLp.of_bound (Measurable.aestronglyMeasurable fun s _ ↦ (Set.toFinite _).measurableSet) 1
      (Filter.Eventually.of_forall hf)
  have hz_props : ∀ t < 5, ∀ i : Fin 2, MemLp (fun ω ↦ (err1Z t ω i).re) 2 err1Mu ∧
      MemLp (fun ω ↦ (err1Z t ω i).im) 2 err1Mu ∧
      ∫ ω, (err1Z t ω i).re ∂err1Mu = 0 ∧ ∫ ω, (err1Z t ω i).im ∂err1Mu = 0 ∧
      ∫ ω, (err1Z t ω i).re ^ 2 ∂err1Mu = 1 ∧ ∫ ω, (err1Z t ω i).im ^ 2 ∂err1Mu = 1 ∧
      ∫ ω, (err1Z t ω i).re * (err1Z t ω i).im ∂err1Mu = 0 := fun t ht i ↦ by
    let tF : Fin 5 := ⟨t, ht⟩
    have hre : (fun ω ↦ (err1Z t ω i).re) =
        fun ω ↦ (1 : ℝ) * err1Bit ((err1Split tF ω).1 ⟨2 * i.1, by omega⟩) :=
      funext fun ω ↦ by simp [err1Z, ht, err1Split, tF]
    have him : (fun ω ↦ (err1Z t ω i).im) =
        fun ω ↦ (1 : ℝ) * err1Bit ((err1Split tF ω).1 ⟨2 * i.1 + 1, by omega⟩) :=
      funext fun ω ↦ by simp [err1Z, ht, err1Split, tF]
    have hsq_re : ∀ ω, (err1Z t ω i).re ^ 2 = 1 := fun ω ↦ by
      simp [err1Z, ht, err1Bit_sq]
    have hsq_im : ∀ ω, (err1Z t ω i).im ^ 2 = 1 := fun ω ↦ by
      simp [err1Z, ht, err1Bit_sq]
    have hmul : (fun ω ↦ (err1Z t ω i).re * (err1Z t ω i).im) = fun ω ↦
        (1 : ℝ) * (err1Bit ((err1Split tF ω).1 ⟨2 * i.1, by omega⟩) *
          err1Bit ((err1Split tF ω).1 ⟨2 * i.1 + 1, by omega⟩)) :=
      funext fun ω ↦ by simp [err1Z, ht, err1Split, tF]
    refine ⟨hz_mem _ fun ω ↦ by simp [err1Z, ht, err1Bit_abs],
      hz_mem _ fun ω ↦ by simp [err1Z, ht, err1Bit_abs], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hre, err1_integral_split_mul tF (fun _ ↦ 1) (fun c ↦ err1Bit (c ⟨2 * i.1, by omega⟩)),
        err1_sum_bit]; simp
    · rw [him,
        err1_integral_split_mul tF (fun _ ↦ 1) (fun c ↦ err1Bit (c ⟨2 * i.1 + 1, by omega⟩)),
        err1_sum_bit]; simp
    · simp_rw [hsq_re]; rw [integral_const, Measure.real_def, hprob.measure_univ]; simp
    · simp_rw [hsq_im]; rw [integral_const, Measure.real_def, hprob.measure_univ]; simp
    · rw [hmul, err1_integral_split_mul tF (fun _ ↦ 1)
          (fun c ↦ err1Bit (c ⟨2 * i.1, by omega⟩) * err1Bit (c ⟨2 * i.1 + 1, by omega⟩)),
        err1_sum_bit_mul (Fin.ne_of_val_ne (by dsimp; omega) :
          (⟨2 * i.1, by omega⟩ : Fin 4) ≠ ⟨2 * i.1 + 1, by omega⟩)]
      simp
  have hindep : ∀ t < 5, IndepFun (err1WLoc t) (err1Z t) err1Mu ∧
      IndepFun (fun ω ↦ normalizeVec (err1WLoc t ω)) (err1Z t) err1Mu := fun t ht ↦ by
    let tF : Fin 5 := ⟨t, ht⟩
    let locOfRest : ({r : Fin 5 // r ≠ tF} → Fin 4 → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun rest ↦ localUpdate (1 / 2) (fun _ ↦ err1WGRest tF rest - err1C0) (err1WGRest tF rest) 1
    have hloc_eq : err1WLoc t = fun ω ↦ locOfRest (err1Split tF ω).2 := funext fun ω ↦ by
      dsimp only [err1WLoc, locOfRest]; rw [← err1WG_eq_rest tF ω]
    have hz_eq : err1Z t = fun ω ↦ err1ZOfC (err1Split tF ω).1 := funext fun ω ↦ by
      ext i; simp [err1Z, err1ZOfC, ht, err1Split, tF]
    rw [hloc_eq, hz_eq]
    exact ⟨(err1_indep_split tF).comp (measurable_of_countable locOfRest)
        (measurable_of_countable err1ZOfC),
      (err1_indep_split tF).comp (measurable_of_countable (normalizeVec ∘ locOfRest))
        (measurable_of_countable err1ZOfC)⟩
  have hbias : ∀ t < 5, ∫ ω, (err1WG (t + 1) ω - err1WLoc t ω) ∂err1Mu ≠ 0 := fun t ht h0 ↦ by
    let tF : Fin 5 := ⟨t, ht⟩
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).integral_comp_comm
      (Integrable.of_finite (μ := err1Mu) (f := fun ω ↦ err1WG (t + 1) ω - err1WLoc t ω))
    simp only [EuclideanSpace.coe_proj] at hc
    have hpt (ω : Err1Ω) : (err1WG (t + 1) ω - err1WLoc t ω) 0 =
        (-(8 / 9) * ((err1WGRest tF (err1Split tF ω).2 0 -
            err1WGRest tF (err1Split tF ω).2 1 + 4) / 4)) * 1 +
          ((2 / 9) * ((err1WGRest tF (err1Split tF ω).2 0 -
            err1WGRest tF (err1Split tF ω).2 1 + 4) / 4)) *
            (err1Bit ((err1Split tF ω).1 0) + err1Bit ((err1Split tF ω).1 1)) := by
      have hev := (err1_recStep_eval (err1_abs_d_le t ω) (err1Z t ω)).1
      change (err1WG (t + 1) ω - err1WLoc t ω) 0 = _ at hev
      rw [hev, ← err1WG_eq_rest tF ω]; simp [err1Z, ht, err1Split, tF]
    have hzero2 : ∫ ω, ((2 / 9) * ((err1WGRest tF (err1Split tF ω).2 0 -
          err1WGRest tF (err1Split tF ω).2 1 + 4) / 4)) *
          (err1Bit ((err1Split tF ω).1 0) + err1Bit ((err1Split tF ω).1 1)) ∂err1Mu = 0 := by
      rw [err1_integral_split_mul tF
          (fun rest ↦ (2 / 9) * ((err1WGRest tF rest 0 - err1WGRest tF rest 1 + 4) / 4))
          (fun c ↦ err1Bit (c 0) + err1Bit (c 1)),
        Finset.sum_add_distrib, err1_sum_bit, err1_sum_bit]; simp
    have hmain : ∫ ω, (err1WG (t + 1) ω - err1WLoc t ω) 0 ∂err1Mu = -(16 / 17 : ℝ) := by
      simp_rw [hpt]
      rw [integral_add Integrable.of_finite Integrable.of_finite, hzero2, add_zero]
      simp_rw [mul_one, ← err1WG_eq_rest tF]
      rw [show (fun ω ↦ -(8 / 9) * ((err1WG t ω 0 - err1WG t ω 1 + 4) / 4)) =
          fun ω ↦ -(2 / 9 : ℝ) * ((err1WG t ω 0 - err1WG t ω 1) + 4) from funext fun _ ↦ by ring,
        integral_const_mul,
        integral_add (f := fun ω ↦ err1WG t ω 0 - err1WG t ω 1) (g := fun _ ↦ (4 : ℝ))
          Integrable.of_finite Integrable.of_finite,
        integral_const, Measure.real_def, hprob.measure_univ, err1_d_int t]
      norm_num
    rw [h0, hmain] at hc; simp at hc
  have hmse : ∀ t < 5,
      ∫ ω, ‖err1WG (t + 1) ω - err1WLoc t ω‖ ^ 2 ∂err1Mu =
        ∫ ω, optMSE 2 1 err1H ![sampleStd (err1WLoc t ω)] err1Alpha ∂err1Mu := fun t ht ↦ by
    let tF : Fin 5 := ⟨t, ht⟩
    have hpt (ω : Err1Ω) : ‖err1WG (t + 1) ω - err1WLoc t ω‖ ^ 2 =
        ((err1WGRest tF (err1Split tF ω).2 0 -
            err1WGRest tF (err1Split tF ω).2 1 + 4) / 4) ^ 2 *
          ((-8 / 9 + (2 / 9) * (err1Bit ((err1Split tF ω).1 0) +
              err1Bit ((err1Split tF ω).1 1))) ^ 2 +
            (8 / 9 + (2 / 9) * (err1Bit ((err1Split tF ω).1 2) +
              err1Bit ((err1Split tF ω).1 3))) ^ 2) := by
      have hev := (err1_recStep_eval (err1_abs_d_le t ω) (err1Z t ω)).2.2.2
      change ‖err1WG (t + 1) ω - err1WLoc t ω‖ ^ 2 = _ at hev
      rw [hev, ← err1WG_eq_rest tF ω]; simp [err1Z, ht, err1Split, tF]
    have hrhs (ω : Err1Ω) : optMSE 2 1 err1H ![sampleStd (err1WLoc t ω)] err1Alpha =
        (16 / 9) * ((err1WGRest tF (err1Split tF ω).2 0 -
            err1WGRest tF (err1Split tF ω).2 1 + 4) / 4) ^ 2 := by
      dsimp only [err1WLoc]
      rw [err1_optMSE, (err1_wLoc_stats (err1_abs_d_le t ω)).2.2.2.1, ← err1WG_eq_rest tF ω]
    simp_rw [hpt, hrhs]
    rw [err1_integral_split_mul tF
        (fun rest ↦ ((err1WGRest tF rest 0 - err1WGRest tF rest 1 + 4) / 4) ^ 2)
        (fun c ↦ (-8 / 9 + (2 / 9) * (err1Bit (c 0) + err1Bit (c 1))) ^ 2 +
          (8 / 9 + (2 / 9) * (err1Bit (c 2) + err1Bit (c 3))) ^ 2),
      err1_sum_mse_noise, integral_const_mul]
    ring
  have hbound : ∀ t < 5,
      472 / 153 ≤ ∫ ω, ‖err1WG t ω - err1C0‖ ^ 2 ∂err1Mu -
        2 * ∫ ω, optMSE 2 1 err1H ![sampleStd (err1WLoc t ω)] err1Alpha ∂err1Mu := fun t _ ↦ by
    have hpt (ω : Err1Ω) : ‖err1WG t ω - err1C0‖ ^ 2 -
        2 * optMSE 2 1 err1H ![sampleStd (err1WLoc t ω)] err1Alpha =
        (5 / 18) * (err1WG t ω 0 - err1WG t ω 1) ^ 2 +
          (1 / 2) * (err1WG t ω 0 + err1WG t ω 1) ^ 2 +
          (-(52 / 9) * (err1WG t ω 0 - err1WG t ω 1) + 40 / 9) := by
      have hstd := (err1_wLoc_stats (err1_abs_d_le t ω)).2.2.2.1
      change sampleStd (err1WLoc t ω) = _ at hstd
      rw [err1_optMSE, hstd, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [err1C0]; ring
    have hpt_le (ω : Err1Ω) : -(52 / 9) * (err1WG t ω 0 - err1WG t ω 1) + 40 / 9 ≤
        ‖err1WG t ω - err1C0‖ ^ 2 -
          2 * optMSE 2 1 err1H ![sampleStd (err1WLoc t ω)] err1Alpha := by
      rw [hpt ω]; nlinarith [sq_nonneg (err1WG t ω 0 - err1WG t ω 1),
        sq_nonneg (err1WG t ω 0 + err1WG t ω 1)]
    have hint := integral_mono (Integrable.of_finite (μ := err1Mu))
      (Integrable.of_finite (μ := err1Mu)) hpt_le
    rw [integral_add (f := fun ω ↦ -(52 / 9) * (err1WG t ω 0 - err1WG t ω 1))
        (g := fun _ ↦ (40 / 9 : ℝ)) Integrable.of_finite Integrable.of_finite,
      integral_const_mul, integral_const, Measure.real_def, hprob.measure_univ,
      ENNReal.toReal_one, one_smul, err1_d_int t,
      integral_sub (f := fun ω ↦ ‖err1WG t ω - err1C0‖ ^ 2)
        (g := fun ω ↦ 2 * optMSE 2 1 err1H ![sampleStd (err1WLoc t ω)] err1Alpha)
        Integrable.of_finite Integrable.of_finite,
      integral_const_mul] at hint
    linarith
  have hF0 : ∫ ω, ‖err1WG 0 ω - err1C0‖ ^ 2 / 2 ∂err1Mu = 1024 / 289 := by
    have hpt (ω : Err1Ω) : ‖err1WG 0 ω - err1C0‖ ^ 2 / 2 = 1024 / 289 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [err1WG, err1W0, err1C0]; norm_num
    simp_rw [hpt]; rw [integral_const, Measure.real_def, hprob.measure_univ]; norm_num
  refine ⟨hprob, hasLipschitzGrad_half_norm_sub_sq c₀, fun w ↦ by dsimp [F]; positivity,
    by norm_num, by norm_num, fun k ↦ by fin_cases k; norm_num [B],
    fun k ↦ by fin_cases k; norm_num [α], by simp [α],
    fun k ↦ by fin_cases k; norm_num [h],
    fun t _ ω ↦ (err1_wLoc_stats (err1_abs_d_le t ω)).2.2.1, hz_props, hindep, hbias, hmse, ?_⟩
  have hwerr : ∀ t, wafelErrorTerm 1 (1 / 2) 1 0 B (mse t) α = mse t := fun t ↦ by
    rw [wafelErrorTerm_def]; simp
  simp_rw [hwerr]
  change 2 * (∫ ω, ‖err1WG 0 ω - err1C0‖ ^ 2 / 2 ∂err1Mu - 0) / ((1 / 2 : ℝ) * 5) +
      ((1 : ℝ) / ((1 / 2 : ℝ) * 5)) *
        ∑ t ∈ Finset.range 5, ∫ ω, ‖err1WG (t + 1) ω - err1WLoc t ω‖ ^ 2 ∂err1Mu <
      (5 : ℝ)⁻¹ * ∑ t ∈ Finset.range 5, ∫ ω, ‖err1WG t ω - err1C0‖ ^ 2 ∂err1Mu
  rw [hF0]
  have hsum_lb : ∑ t ∈ Finset.range 5, (472 / 153 : ℝ) ≤
      ∑ t ∈ Finset.range 5, (∫ ω, ‖err1WG t ω - err1C0‖ ^ 2 ∂err1Mu -
        2 * ∫ ω, ‖err1WG (t + 1) ω - err1WLoc t ω‖ ^ 2 ∂err1Mu) :=
    Finset.sum_le_sum fun t ht ↦ by
      have ht' := Finset.mem_range.mp ht
      rw [hmse t ht']; exact hbound t ht'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hsum_lb
  linarith

/-- Counterexample to Appendix A (`lines 880–888`): even when the aggregation error has
unconditional expectation zero (`∀ t, ∫ ω, err t ω ∂μ = 0`), Theorem 2's bound fails at `τ = 1`
without conditional orthogonality `herr_orth` (`9 / 10 < 1`). -/
theorem erratum_theorem2_zeroMean_err_counterexample :
    let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let gradF : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let wG : ℕ → Bool → EuclideanSpace ℝ (Fin 1) :=
      fun _ ω ↦ WithLp.toLp 2 (fun _ ↦ if ω then (1 : ℝ) else -1)
    let err : ℕ → Bool → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ (1 / 2 : ℝ) • wG t ω
    let B : Fin 1 → ℕ := ![1]
    let α : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let mse : ℕ → ℝ := fun _ ↦ 1 / 4
    IsProbabilityMeasure μ ∧ TauCeti.HasLipschitzGrad 1 F gradF ∧ (∀ w, (0 : ℝ) ≤ F w) ∧
      (0 : ℝ) < 1 / 2 ∧ 1 - (1 : ℝ) * (1 / 2) ≥ 0 ∧ (∀ t, ∫ ω, err t ω ∂μ = 0) ∧
      (∀ t ω, wG (t + 1) ω =
        (∑ k : Fin 1, α t k • localUpdate (1 / 2) (fun _ ↦ gradF (wG t ω)) (wG t ω) 1) +
          err t ω) ∧
      (∀ t, ∫ ω, ‖err t ω‖ ^ 2 ∂μ = mse t) ∧
      2 * (∫ ω, F (wG 0 ω) ∂μ - 0) / ((1 / 2 : ℝ) * 5) +
        ((1 : ℝ) / ((1 / 2 : ℝ) * 5)) *
          ∑ t ∈ Finset.range 5, wafelErrorTerm 1 (1 / 2) 1 0 B (mse t) (α t) <
        (5 : ℝ)⁻¹ * ∑ t ∈ Finset.range 5, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ := by
  intro μ F gradF wG err B α mse
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_univ,
      show (ENat.card Bool : ℝ≥0∞) = 2 by simp]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have : IsProbabilityMeasure μ := hprob
  have hint_eq : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = (2 : ℝ)⁻¹ * (f false + f true) := fun f ↦ by
    rw [integral_smul_measure, integral_count, smul_eq_mul]
    simp [add_comm]
  have herr_mean : ∀ t, ∫ ω, err t ω ∂μ = 0 := fun t ↦ by
    ext i
    have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) i).integral_comp_comm
      (Integrable.of_finite (μ := μ) (f := err t))
    simp only [EuclideanSpace.coe_proj] at hcomp
    rw [← hcomp, hint_eq]
    simp [err, wG]
  have hw_step : ∀ t ω, wG (t + 1) ω =
      (∑ k : Fin 1, α t k • localUpdate (1 / 2) (fun _ ↦ gradF (wG t ω)) (wG t ω) 1) +
        err t ω := fun t ω ↦ by
    ext i; simp [wG, err, α, gradF, localUpdate_succ, localUpdate_zero]
  have herr_mse : ∀ t, ∫ ω, ‖err t ω‖ ^ 2 ∂μ = mse t := fun t ↦ by
    have hnorm : ∀ ω, ‖err t ω‖ ^ 2 = 1 / 4 := fun ω ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      cases ω <;> simp [err, wG] <;> norm_num
    simp_rw [hnorm]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hF0 : ∫ ω, F (wG 0 ω) ∂μ = 1 / 2 := by
    have hval : ∀ ω, F (wG 0 ω) = 1 / 2 := fun ω ↦ by
      dsimp only [F]; rw [EuclideanSpace.norm_sq_eq]
      cases ω <;> simp [wG]
    simp_rw [hval]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hg_val : ∀ t, ∫ ω, ‖gradF (wG t ω)‖ ^ 2 ∂μ = 1 := fun t ↦ by
    have hval : ∀ ω, ‖gradF (wG t ω)‖ ^ 2 = 1 := fun ω ↦ by
      dsimp only [gradF]; rw [EuclideanSpace.norm_sq_eq]
      cases ω <;> simp [wG]
    simp_rw [hval]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hwt : ∀ t, wafelErrorTerm 1 (1 / 2) 1 0 B (mse t) (α t) = 1 / 4 := fun t ↦ by
    rw [wafelErrorTerm_def]; simp [mse]
  refine ⟨hprob, TauCeti.hasLipschitzGrad_half_norm_sq, fun w ↦ by dsimp [F]; positivity,
    by norm_num, by norm_num, herr_mean, hw_step, herr_mse, ?_⟩
  simp_rw [hF0, hwt, hg_val]
  norm_num

/-! ### Erratum 3: Appendix A variance-splitting identities (905) and (945) -/

/-- Counterexample to Appendix A `eqs. (905)` and `(945)`: on a 4-point fair-coin trajectory with
a valid martingale-difference stochastic gradient error `δ` of unit variance `σg = 1`, `K = 1`,
`B = ![1]`, `τ = 2`, `η = 1 / 5` (satisfying both the source and repaired step-size bounds
`14 / 25 ≥ 0` and `3 / 25 ≥ 0`): (i) on `F₁(w) = ‖w‖² / 2`, the variance-splitting equality fails
(`41 / 25 ≠ 51 / 25`), and (ii) on the `1`-smooth bounded-below function `F₂` (`≥ -1`), the LHS
strictly exceeds the RHS (`61 / 25 > 51 / 25`), refuting even the `≤` direction. -/
theorem erratum_appendixA_variance_split_905_945_false :
    let Ω := Fin 2 → Bool
    let proj : ℕ → Ω → Ω := fun n ω j ↦ if j.1 < n then ω j else false
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
      ⟨fun n ↦ MeasurableSpace.comap (proj n) inferInstance,
       fun n m hnm ↦ by
         have hc : proj n = proj n ∘ proj m := by
           ext ω j; dsimp [proj]; split_ifs <;> [rfl; omega; rfl]
         change MeasurableSpace.comap (proj n) inferInstance ≤
           MeasurableSpace.comap (proj m) inferInstance
         rw [hc]
         exact measurable_iff_comap_le.mp
           ((measurable_pi_iff.mpr fun j ↦ by
             by_cases hj : j.1 < n
             · simp only [proj, hj, ↓reduceIte]; exact measurable_pi_apply j
             · simp [proj, hj]).comp
             (measurable_iff_comap_le.mpr le_rfl)),
       fun n ↦ measurable_iff_comap_le.mp (measurable_pi_iff.mpr fun j ↦ by
         by_cases hj : j.1 < n
         · simp only [proj, hj, ↓reduceIte]; exact measurable_pi_apply j
         · simp [proj, hj, measurable_const])⟩
    let μ : Measure Ω := (4 : ℝ≥0∞)⁻¹ • Measure.count
    let δ : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun j ω ↦
      if h : j < 2 then WithLp.toLp 2 (fun _ ↦ if ω ⟨j, h⟩ then (1 : ℝ) else -1) else 0
    let F₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ ‖w‖ ^ 2 / 2
    let gradF₁ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let stG₁ : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun j ω ↦
      if j = 0 then δ 0 ω else (-(1 / 5 : ℝ) • δ 0 ω) + δ 1 ω
    let F₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦
      if |w 0| ≤ 1 then -(w 0) ^ 2 / 2 else (|w 0| - 2) ^ 2 / 2 - 1
    let gradF₂ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun w ↦
      WithLp.toLp 2 (fun _ ↦
        if w 0 ≤ -1 then w 0 + 2 else if w 0 ≤ 1 then -w 0 else w 0 - 2)
    let stG₂ : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun j ω ↦
      if j = 0 then δ 0 ω else ((1 / 5 : ℝ) • δ 0 ω) + δ 1 ω
    IsProbabilityMeasure μ ∧ IsMartingaleDifference δ ℱ μ ∧
      (∀ j < 2, ∫ ω, ‖δ j ω‖ ^ 2 ∂μ = 1) ∧
      TauCeti.HasLipschitzGrad 1 F₁ gradF₁ ∧ TauCeti.HasLipschitzGrad 1 F₂ gradF₂ ∧
      (∀ w, (-1 : ℝ) ≤ F₂ w) ∧
      1 - (1 : ℝ) ^ 2 * (1 / 5) ^ 2 / 2 * 2 * (2 - 1) - 1 * (1 / 5) * 2 ≥ 0 ∧
      1 - (1 : ℝ) ^ 2 * (1 / 5) ^ 2 * 2 * (2 - 1) - 2 * 1 * (1 / 5) * 2 ≥ 0 ∧
      (∀ ω, ∀ j < 2, δ j ω = stG₁ j ω - gradF₁ (localUpdate (1 / 5) (fun m ↦ stG₁ m ω) 0 j)) ∧
      (∀ ω, ∀ j < 2, δ j ω = stG₂ j ω - gradF₂ (localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 j)) ∧
      ∫ ω, ‖∑ j ∈ Finset.range 2, stG₁ j ω‖ ^ 2 ∂μ ≠
        ∫ ω, ‖∑ j ∈ Finset.range 2, gradF₁ (localUpdate (1 / 5) (fun m ↦ stG₁ m ω) 0 j)‖ ^ 2
            ∂μ +
          ∫ ω, ‖∑ j ∈ Finset.range 2, δ j ω‖ ^ 2 ∂μ ∧
      ∫ ω, ‖∑ j ∈ Finset.range 2, gradF₂ (localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 j)‖ ^ 2 ∂μ +
          ∫ ω, ‖∑ j ∈ Finset.range 2, δ j ω‖ ^ 2 ∂μ <
        ∫ ω, ‖∑ j ∈ Finset.range 2, stG₂ j ω‖ ^ 2 ∂μ := by
  intro Ω proj ℱ μ δ F₁ gradF₁ stG₁ F₂ gradF₂ stG₂
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, smul_eq_mul, Measure.count_univ,
      show (ENat.card Ω : ℝ≥0∞) = 4 by simp [Ω]]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have : IsProbabilityMeasure μ := hprob
  have hint_eq : ∀ f : Ω → ℝ, ∫ ω, f ω ∂μ = (4 : ℝ)⁻¹ * ∑ ω : Ω, f ω := fun f ↦ by
    rw [integral_smul_measure, integral_count, smul_eq_mul]; norm_num
  let flip : Fin 2 → Ω → Ω := fun j ω i ↦ if i = j then !(ω j) else ω i
  have hflip_int : ∀ (j : Fin 2) (f : Ω → EuclideanSpace ℝ (Fin 1)),
      (∀ ω, f (flip j ω) = -f ω) → ∫ ω, f ω ∂μ = 0 := by
    intro j f hf
    have hinv : Function.Involutive (flip j) := fun ω ↦ by
      ext i; by_cases h : i = j <;> simp [flip, h]
    rw [integral_smul_measure, integral_count]
    have hs := Equiv.sum_comp hinv.toPerm f
    simp only [Function.Involutive.coe_toPerm, hf, Finset.sum_neg_distrib] at hs
    have h2 : (2 : ℝ) • ∑ ω : Ω, f ω = 0 := by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hs.symm
    rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, smul_zero]
  have hmd : IsMartingaleDifference δ ℱ μ := by
    refine isMartingaleDifference_iff.mpr ⟨fun j ↦ ?_, fun _ ↦ Integrable.of_finite, fun j ↦ ?_⟩
    · by_cases hj : j < 2
      · have hm : Measurable (δ j) := fun s _ ↦ (Set.toFinite (δ j ⁻¹' s)).measurableSet
        have hproj : ∀ ω, δ j (proj (j + 1) ω) = δ j ω := fun ω ↦ by
          ext _; simp only [δ, hj, ↓reduceDIte, proj, Nat.lt_succ_of_le (le_refl j), ↓reduceIte]
        rw [show δ j = δ j ∘ proj (j + 1) from funext fun ω ↦ (hproj ω).symm]
        exact (hm.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
      · rw [show δ j = 0 from funext fun ω ↦ by simp only [δ, hj, ↓reduceDIte]; rfl]
        exact stronglyMeasurable_zero
    · by_cases hj : j < 2
      · symm; refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le j) Integrable.of_finite
          (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_) aestronglyMeasurable_zero
        rw [show (∫ x in s, (0 : Ω → EuclideanSpace ℝ (Fin 1)) x ∂μ) = 0 by simp,
          ← integral_indicator (ℱ.le j _ hs)]
        symm; obtain ⟨t, _, rfl⟩ := hs
        refine hflip_int ⟨j, hj⟩ _ fun ω ↦ ?_
        have hw : proj j (flip ⟨j, hj⟩ ω) = proj j ω := by
          ext i; dsimp [proj, flip]; split_ifs with h1 h2
          · rw [h2] at h1; exact absurd h1 (lt_irrefl _)
          · rfl
          · rfl
        have hm : flip ⟨j, hj⟩ ω ∈ proj j ⁻¹' t ↔ ω ∈ proj j ⁻¹' t := by simp [hw]
        have hd : δ j (flip ⟨j, hj⟩ ω) = -δ j ω := by
          ext _; simp only [δ, hj, ↓reduceDIte, PiLp.neg_apply]
          have hfl : flip ⟨j, hj⟩ ω ⟨j, hj⟩ = !(ω ⟨j, hj⟩) := by simp [flip]
          rw [hfl]; cases ω ⟨j, hj⟩ <;> simp
        by_cases h : ω ∈ proj j ⁻¹' t <;> simp [h, hm, hd]
      · rw [show δ j = 0 from funext fun ω ↦ by simp only [δ, hj, ↓reduceDIte]; rfl, condExp_zero]
  have hvar : ∀ j < 2, ∫ ω, ‖δ j ω‖ ^ 2 ∂μ = 1 := fun j hj ↦ by
    have h1 : ∀ ω, ‖δ j ω‖ ^ 2 = 1 := fun ω ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp only [δ, hj, ↓reduceDIte]
      cases ω ⟨j, hj⟩ <;> simp
    simp_rw [h1]; rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have hF2_lb : ∀ w, (-1 : ℝ) ≤ F₂ w := fun w ↦ by
    dsimp [F₂]; split_ifs with h
    · have h1 := abs_le.mp h; nlinarith
    · have := sq_nonneg (|w 0| - 2); linarith
  have hδ1 : ∀ ω, ∀ j < 2,
      δ j ω = stG₁ j ω - gradF₁ (localUpdate (1 / 5) (fun m ↦ stG₁ m ω) 0 j) := fun ω j hj ↦ by
    interval_cases j
    · simp [stG₁, gradF₁, localUpdate_zero]
    · simp [stG₁, gradF₁, localUpdate_succ, localUpdate_zero]
  have hδ2 : ∀ ω, ∀ j < 2,
      δ j ω = stG₂ j ω - gradF₂ (localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 j) := fun ω j hj ↦ by
    interval_cases j
    · ext _; simp [stG₂, gradF₂, localUpdate_zero]; norm_num
    · ext _
      have h0 : localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 1 0 =
          -((1 / 5 : ℝ) * (if ω 0 then 1 else -1)) := by
        simp [localUpdate_succ, localUpdate_zero, stG₂, δ]
      simp only [stG₂, gradF₂, PiLp.sub_apply, Fin.isValue, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      change (δ 1 ω).ofLp 0 =
        ((1 / 5 : ℝ) • δ 0 ω + δ 1 ω).ofLp 0 -
          (if localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 1 0 ≤ -1 then
            localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 1 0 + 2
          else if localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 1 0 ≤ 1 then
            -localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 1 0
          else localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 1 0 - 2)
      simp only [h0, δ]; by_cases h0b : ω 0 <;> simp [h0b] <;> norm_num
  have hsum_eval : ∀ (c : ℝ) (f : Ω → EuclideanSpace ℝ (Fin 1)),
      (∀ ω, ‖f ω‖ ^ 2 = ((if ω 0 then c else -c) + (if ω 1 then (1 : ℝ) else -1)) ^ 2) →
      ∫ ω, ‖f ω‖ ^ 2 ∂μ = c ^ 2 + 1 := fun c f hf ↦ by
    rw [hint_eq]; simp_rw [hf]
    have hsplit : ∀ g : Ω → ℝ, ∑ ω : Ω, g ω =
        (g ![false, false] + g ![false, true]) + (g ![true, false] + g ![true, true]) :=
      fun g ↦ by
        rw [show ∑ ω : Ω, g ω = ∑ a : Bool, ∑ b : Bool, g ![a, b] from
          (Fintype.sum_equiv ((Fin.consEquiv (fun _ : Fin 2 ↦ Bool)).symm.trans
            (Equiv.prodCongr (Equiv.refl Bool) (Equiv.funUnique (Fin 1) Bool))) g
            (fun p ↦ g ![p.1, p.2]) fun ω ↦ by congr; ext i; fin_cases i <;> rfl).trans
            (Fintype.sum_prod_type _)]
        simp; ring
    rw [hsplit]; norm_num; ring
  have h_stG1 : ∫ ω, ‖∑ j ∈ Finset.range 2, stG₁ j ω‖ ^ 2 ∂μ = 41 / 25 := by
    refine (hsum_eval (4 / 5) _ fun ω ↦ ?_).trans (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_one, EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, PiLp.add_apply, stG₁, δ, Fin.isValue]
    by_cases h0b : ω 0 <;> by_cases h1b : ω 1 <;> simp [h0b, h1b] <;> norm_num
  have h_det1 :
      ∫ ω, ‖∑ j ∈ Finset.range 2, gradF₁ (localUpdate (1 / 5) (fun m ↦ stG₁ m ω) 0 j)‖ ^ 2 ∂μ =
        1 / 25 := by
    have hval : ∀ ω, ‖∑ j ∈ Finset.range 2,
        gradF₁ (localUpdate (1 / 5) (fun m ↦ stG₁ m ω) 0 j)‖ ^ 2 = 1 / 25 := fun ω ↦ by
      rw [Finset.sum_range_succ, Finset.sum_range_one, EuclideanSpace.norm_sq_eq]
      simp [gradF₁, localUpdate_succ, localUpdate_zero, stG₁, δ]; norm_num
    simp_rw [hval]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  have h_ns : ∫ ω, ‖∑ j ∈ Finset.range 2, δ j ω‖ ^ 2 ∂μ = 2 := by
    refine (hsum_eval 1 _ fun ω ↦ ?_).trans (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_one, EuclideanSpace.norm_sq_eq]
    simp [δ]
  have h_stG2 : ∫ ω, ‖∑ j ∈ Finset.range 2, stG₂ j ω‖ ^ 2 ∂μ = 61 / 25 := by
    refine (hsum_eval (6 / 5) _ fun ω ↦ ?_).trans (by norm_num)
    rw [Finset.sum_range_succ, Finset.sum_range_one, EuclideanSpace.norm_sq_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, PiLp.add_apply, stG₂, δ, Fin.isValue]
    by_cases h0b : ω 0 <;> by_cases h1b : ω 1 <;> simp [h0b, h1b] <;> norm_num
  have h_det2 :
      ∫ ω, ‖∑ j ∈ Finset.range 2, gradF₂ (localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 j)‖ ^ 2 ∂μ =
        1 / 25 := by
    have hval : ∀ ω, ‖∑ j ∈ Finset.range 2,
        gradF₂ (localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 j)‖ ^ 2 = 1 / 25 := fun ω ↦ by
      rw [Finset.sum_range_succ, Finset.sum_range_one, EuclideanSpace.norm_sq_eq]
      have hgz : gradF₂ 0 = 0 := by ext _; simp [gradF₂]
      have h0 : localUpdate (1 / 5) (fun m ↦ stG₂ m ω) 0 1 0 =
          -((1 / 5 : ℝ) * (if ω 0 then 1 else -1)) := by
        simp [localUpdate_succ, localUpdate_zero, stG₂, δ]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, localUpdate_zero, hgz, zero_add]
      dsimp only [gradF₂]
      simp only [h0]; by_cases h0b : ω 0 <;> simp [h0b] <;> norm_num
    simp_rw [hval]
    rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
  refine ⟨hprob, hmd, hvar, TauCeti.hasLipschitzGrad_half_norm_sq, hasLipschitzGrad_doubleWell,
    hF2_lb, by norm_num, by norm_num, hδ1, hδ2, ?_, ?_⟩
  · rw [h_stG1, h_det1, h_ns]; norm_num
  · rw [h_stG2, h_det2, h_ns]; norm_num

/-! ### Errata 4 & 5: Section IV Remarks 5 and 9 -/

/-- Counterexample to Section IV Remark 5 (`line 474`): the quadratic mismatch term in Remark 3
is scaled by `η² * σg² * τ`, not `η² * (σg² / B) * τ`, failing whenever `B ≠ 1`. -/
theorem erratum_remark5_scaling_factor_false :
    let B : Fin 1 → ℕ := ![2]
    let η : ℝ := 1; let σg : ℝ := 1; let τ : ℕ := 1
    totalBatch B = 2 ∧
      η ^ 2 * σg ^ 2 * (τ : ℝ) ≠ η ^ 2 * (σg ^ 2 / (totalBatch B : ℝ)) * (τ : ℝ) := by
  simp [totalBatch_def]

/-- Counterexample to Section IV Remark 9 (`lines 487–490`): when `τ ≥ 2` and batch sizes are
unequal, `batchWeightVec B` does not minimize the zero-MSE error term `wafelErrorTerm` (even under
the stricter repaired step-size condition). -/
theorem erratum_remark9_zero_mse_minimizer_false :
    let B : Fin 2 → ℕ := ![1, 3]
    let α : Fin 2 → ℝ := ![15 / 64, 49 / 64]
    (∀ k : Fin 2, 0 < B k) ∧
      1 - (1 : ℝ) ^ 2 * (1 / 8) ^ 2 / 2 * 2 * (2 - 1) - 1 * (1 / 8) * 2 ≥ 0 ∧
      1 - (1 : ℝ) ^ 2 * (1 / 8) ^ 2 * 2 * (2 - 1) - 2 * 1 * (1 / 8) * 2 ≥ 0 ∧
      (∀ k : Fin 2, 0 ≤ α k) ∧ ∑ k : Fin 2, α k = 1 ∧
      wafelErrorTerm 1 (1 / 8) 2 1 B 0 α <
        wafelErrorTerm 1 (1 / 8) 2 1 B 0 (batchWeightVec B) := by
  intro B α
  refine ⟨fun k ↦ by fin_cases k <;> norm_num [B], by norm_num, by norm_num,
    fun k ↦ by fin_cases k <;> norm_num [α], by simp [Fin.sum_univ_two, α]; norm_num, ?_⟩
  simp [wafelErrorTerm_def, batchWeightVec_apply, totalBatch_def, invBatchVec_apply,
    Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, B, α]
  norm_num

/-! ### Erratum 6: Theorem 3 proof positivity/sign claims (`lines 545–549`) -/

private lemma inv_mulVec_of_mulVec {K : ℕ} {G : Matrix (Fin K) (Fin K) ℝ} (hG : G.PosDef)
    {v rhs : Fin K → ℝ} (hv : G *ᵥ v = rhs) : G⁻¹ *ᵥ rhs = v := by
  have hu := (Matrix.isUnit_iff_isUnit_det G).mp hG.isUnit
  rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hu, Matrix.one_mulVec]

private lemma mseMatrix_one_one :
    mseMatrix ![1 + Complex.I, 1 + Complex.I] 1 ![1, 1] =
      Matrix.of ![![3 / 5, -2 / 5], ![-2 / 5, 3 / 5]] := by
  have hA : (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (1 : ℝ) • ((channelMatrix ![1 + Complex.I, 1 + Complex.I])ᵀ *
        channelMatrix ![1 + Complex.I, 1 + Complex.I]) = Matrix.of ![![3, 2], ![2, 3]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hAinv : (Matrix.of ![![3, 2], ![2, 3]] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
      Matrix.of ![![3 / 5, -2 / 5], ![-2 / 5, 3 / 5]] := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [mseMatrix_def, hA, hAinv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Counterexamples refuting all three sign/positivity claims in Theorem 3's proof (`line 547`):
(1) `costMatrix` under strictly first-quadrant channels can have negative off-diagonal entries;
(2) a positive-definite matrix with strictly positive entries can have negative entries in `M⁻¹`
and `N⁻¹ *ᵥ 1`; and (3) for strictly first-quadrant channels at both `τ = 1` (`c = 0`, `K = 3`) and
`τ = 2` (`c ≠ 0`, `K = 2`, satisfying the repaired step-size condition), `optimalAlpha G c` can
have a strictly negative coordinate. -/
theorem erratum_theorem3_sign_claims_false :
    (let h : Fin 2 → ℂ := ![1 + Complex.I, 1 + Complex.I]
     (∀ k : Fin 2, 0 < (h k).re ∧ 0 < (h k).im) ∧
       costMatrix 1 1 h ![1, 1] (1 / 10) 1 1 ![1, 1] 0 1 < 0) ∧
    (let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
     let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 5]]
     M.PosDef ∧ (∀ i j, 0 < M i j) ∧ M⁻¹ 0 1 < 0 ∧
       N.PosDef ∧ (∀ i j, 0 < N i j) ∧ (N⁻¹ *ᵥ onesK 2) 1 < 0) ∧
    (let h₃ : Fin 3 → ℂ := ![4 + Complex.I, 1 + 3 * Complex.I, 3 + 3 * Complex.I]
     let G₃ := costMatrix 1 10 h₃ ![1, 1, 2] (1 / 10) 10 1 ![1000, 1000, 1]
     (∀ k : Fin 3, 0 < (h₃ k).re ∧ 0 < (h₃ k).im) ∧
       G₃.PosDef ∧ optimalAlpha G₃ 0 1 < 0) ∧
    (let h₂ : Fin 2 → ℂ := ![1 + Complex.I, 1 + Complex.I]
     let G₂ := costMatrix 1 1 h₂ ![1, 1] (1 / 5) 100 2 ![1, 100]
     let c₂ := costLinear 1 (1 / 5) 2 100 ![1, 100]
     (∀ k : Fin 2, 0 < (h₂ k).re ∧ 0 < (h₂ k).im) ∧
       1 - (1 : ℝ) ^ 2 * (1 / 5) ^ 2 / 2 * 2 * (2 - 1) - 1 * (1 / 5) * 2 ≥ 0 ∧
       1 - (1 : ℝ) ^ 2 * (1 / 5) ^ 2 * 2 * (2 - 1) - 2 * 1 * (1 / 5) * 2 ≥ 0 ∧
       G₂.PosDef ∧ optimalAlpha G₂ c₂ 0 < 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun k ↦ by fin_cases k <;> simp, ?_⟩
    rw [costMatrix_def, mseMatrix_one_one]
    simp; norm_num
  · let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
    let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![2, 5]]
    have hM_herm : M.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    have hM_pd : M.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦ by
      have hne : x 0 ^ 2 + x 1 ^ 2 > 0 := by
        by_contra h0; apply hx; ext i; fin_cases i <;> dsimp <;>
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hval : star x ⬝ᵥ (M *ᵥ x) =
          (x 0 + x 1) ^ 2 + (x 0 ^ 2 + x 1 ^ 2) := by
        simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hval]; linarith [sq_nonneg (x 0 + x 1)]
    have hMinv : M⁻¹ = Matrix.of ![![2 / 3, -1 / 3], ![-1 / 3, 2 / 3]] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hN_herm : N.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [N]
    have hN_pd : N.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos hN_herm fun x hx ↦ by
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h0; push Not at h0; apply hx; ext i; fin_cases i <;> simp [h0]
      have hval : star x ⬝ᵥ (N *ᵥ x) = (x 0 + 2 * x 1) ^ 2 + x 1 ^ 2 := by
        simp [N, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hval]
      rcases hne with h0 | h1
      · by_cases hx1 : x 1 = 0
        · rw [hx1]; nlinarith [sq_pos_of_ne_zero h0]
        · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hx1)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
    have hNinv : N⁻¹ = Matrix.of ![![5, -2], ![-2, 1]] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [N, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    refine ⟨hM_pd, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M],
      by rw [hMinv]; norm_num, hN_pd, fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [N],
      by rw [hNinv]; simp [Matrix.mulVec, dotProduct, onesK_apply, Fin.sum_univ_two]⟩
  · let h₃ : Fin 3 → ℂ := ![4 + Complex.I, 1 + 3 * Complex.I, 3 + 3 * Complex.I]
    let B₃ : Fin 3 → ℕ := ![1000, 1000, 1]
    let σ₃ : Fin 3 → ℝ := ![1, 1, 2]
    let G₃ := costMatrix 1 10 h₃ σ₃ (1 / 10) 10 1 B₃
    have hG₃ : G₃.PosDef := costMatrix_posDef 1 (by norm_num) h₃ σ₃ (1 / 10) 10 1
      (fun k ↦ by fin_cases k <;> norm_num [B₃]) (Or.inl ⟨by norm_num, by norm_num, Nat.one_pos⟩)
    let A₃ := (1 : Matrix (Fin 3) (Fin 3) ℝ) +
      (10 : ℝ) • ((channelMatrix h₃)ᵀ * channelMatrix h₃)
    have hA₃ : A₃.PosDef := one_add_snr_channel_posDef h₃ (by norm_num)
    let v₃ : Fin 3 → ℝ :=
      ![894447000 / 39698747, -86245000 / 39698747, 69717841 / 18044885]
    let u₃ : Fin 3 → ℝ :=
      ![38804300 / 39698747, 39784992 / 39698747, -25836478 / 18044885]
    have hu₃ : A₃ *ᵥ u₃ = Matrix.diagonal σ₃ *ᵥ v₃ := by
      ext i; fin_cases i <;>
        simp [A₃, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
          Fin.sum_univ_three, h₃, σ₃, u₃, v₃] <;> norm_num
    have hA₃inv_u : A₃⁻¹ *ᵥ (Matrix.diagonal σ₃ *ᵥ v₃) = u₃ := inv_mulVec_of_mulVec hA₃ hu₃
    have hG₃v : G₃ *ᵥ v₃ = onesK 3 := by
      have hmul : mseMatrix h₃ 10 σ₃ *ᵥ v₃ = Matrix.diagonal σ₃ *ᵥ u₃ := by
        rw [mseMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        change Matrix.diagonal σ₃ *ᵥ (A₃⁻¹ *ᵥ (Matrix.diagonal σ₃ *ᵥ v₃)) = _
        rw [hA₃inv_u]
      rw [show G₃ = costMatrix 1 10 h₃ σ₃ (1 / 10) 10 1 B₃ from rfl, costMatrix_def,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hmul]
      ext i; fin_cases i <;>
        simp [Matrix.mulVec_diagonal, invBatchVec_apply, B₃, σ₃, u₃, v₃, onesK_apply] <;> norm_num
    have hG₃inv_1 : G₃⁻¹ *ᵥ onesK 3 = v₃ := inv_mulVec_of_mulVec hG₃ hG₃v
    have hdenom : 0 < onesK 3 ⬝ᵥ (G₃⁻¹ *ᵥ onesK 3) := onesK_dot_inv_mulVec_onesK_pos hG₃
    rw [hG₃inv_1] at hdenom
    refine ⟨fun k ↦ by fin_cases k <;> simp, hG₃, ?_⟩
    rw [optimalAlpha_zero_eq_dualAlpha, dualAlpha_def, Pi.smul_apply, smul_eq_mul, hG₃inv_1]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hdenom) (by norm_num [v₃])
  · let h₂ : Fin 2 → ℂ := ![1 + Complex.I, 1 + Complex.I]
    let B₂ : Fin 2 → ℕ := ![1, 100]
    let G₂ := costMatrix 1 1 h₂ ![1, 1] (1 / 5) 100 2 B₂
    let c₂ := costLinear 1 (1 / 5) 2 100 B₂
    have hG₂ : G₂.PosDef := costMatrix_posDef 1 (by norm_num) h₂ ![1, 1] (1 / 5) 100 2
      (fun k ↦ by fin_cases k <;> norm_num [B₂]) (Or.inl ⟨by norm_num, by norm_num, Nat.two_pos⟩)
    have hG₂_eq : G₂ = Matrix.of ![![4003 / 5, -2 / 5], ![-2 / 5, 43 / 5]] := by
      rw [show G₂ = costMatrix 1 1 h₂ ![1, 1] (1 / 5) 100 2 B₂ from rfl, costMatrix_def,
        show h₂ = ![1 + Complex.I, 1 + Complex.I] from rfl, mseMatrix_one_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [invBatchVec_apply, B₂] <;> norm_num
    let v₁ : Fin 2 → ℝ := ![1 / 765, 89 / 765]
    let vc : Fin 2 → ℝ := ![1912 / 19125, 1868 / 19125]
    have hG₂v1 : G₂⁻¹ *ᵥ onesK 2 = v₁ := inv_mulVec_of_mulVec hG₂ (by
      rw [hG₂_eq]; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v₁, onesK_apply] <;> norm_num)
    have hG₂vc : G₂⁻¹ *ᵥ c₂ = vc := inv_mulVec_of_mulVec hG₂ (by
      rw [hG₂_eq]; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, vc, c₂, costLinear_def,
          invBatchVec_apply, B₂] <;> norm_num)
    refine ⟨fun k ↦ by fin_cases k <;> simp, by norm_num, by norm_num, hG₂, ?_⟩
    rw [optimalAlpha_def, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hG₂v1, hG₂vc]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two, onesK_apply]
    norm_num [v₁, vc]

/-! ### Erratum 7: Eq. `(558)` RHS (`lines 558–560`) and Remark 10 (`lines 561–563`) -/

/-- Counterexamples to Section V eq. `(558)` RHS (`lines 558–560`) and Remark 10 (`lines 561–563`):
(1) for non-diagonal `Hᵀ * H` with strictly first-quadrant channels `h = ![1 + i, 1 + i]` and
singular values `2, 0`, the exact optimal cost `3 / 5` disagrees with the singular-value RHS
`3 / 4`; (2) under strictly first-quadrant channels `h₁ = ![1 + i, 3 + i]` and
`h₂ = ![4 + i, 1 + 2i]`, `H₂` has strictly larger singular values than `H₁`
(`(H₂ H₂ᵀ - H₁ H₁ᵀ).PosDef` and each sorted singular value increases by `1`: `2 ± √2` vs
`3 ± √2`), yet `optimalCost` strictly increases from `428 / 3917` to `989 / 5436`. -/
theorem erratum_eq558_rhs_and_remark10_false :
    (let h : Fin 2 → ℂ := ![1 + Complex.I, 1 + Complex.I]
     let B : Fin 2 → ℕ := ![1, 1]
     let v : Fin 2 → ℝ := ![2, 0]
     let G := costMatrix 1 1 h ![1, 1] 1 1 1 B
     (∀ k : Fin 2, 0 < (h k).re ∧ 0 < (h k).im) ∧
       (∀ lam : ℝ, Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
           channelMatrix h * (channelMatrix h)ᵀ) =
         (lam - v 0 ^ 2) * (lam - v 1 ^ 2)) ∧
       (onesK 2 ⬝ᵥ (G⁻¹ *ᵥ onesK 2))⁻¹ ≠ (∑ k : Fin 2, ((1 : ℝ) * 1 ^ 2 *
         (1 + 1 * v k ^ 2)⁻¹ + 1 ^ 2 * 1 ^ 2 / (B k : ℝ))⁻¹)⁻¹) ∧
    (let h₁ : Fin 2 → ℂ := ![1 + Complex.I, 3 + Complex.I]
     let h₂ : Fin 2 → ℂ := ![4 + Complex.I, 1 + 2 * Complex.I]
     let B : Fin 2 → ℕ := ![1, 100]
     let v₁ : Fin 2 → ℝ := ![2 + Real.sqrt 2, 2 - Real.sqrt 2]
     let v₂ : Fin 2 → ℝ := ![3 + Real.sqrt 2, 3 - Real.sqrt 2]
     let G₁ := costMatrix 1 1 h₁ ![1, 1] 1 1 1 B
     let G₂ := costMatrix 1 1 h₂ ![1, 1] 1 1 1 B
     (∀ k : Fin 2, 0 < (h₁ k).re ∧ 0 < (h₁ k).im ∧ 0 < (h₂ k).re ∧ 0 < (h₂ k).im) ∧
       0 < v₁ 1 ∧ v₁ 1 < v₁ 0 ∧ 0 < v₂ 1 ∧ v₂ 1 < v₂ 0 ∧ (∀ k : Fin 2, v₁ k < v₂ k) ∧
       (∀ lam : ℝ, Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
           channelMatrix h₁ * (channelMatrix h₁)ᵀ) =
         (lam - v₁ 0 ^ 2) * (lam - v₁ 1 ^ 2)) ∧
       (∀ lam : ℝ, Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
           channelMatrix h₂ * (channelMatrix h₂)ᵀ) =
         (lam - v₂ 0 ^ 2) * (lam - v₂ 1 ^ 2)) ∧
       (channelMatrix h₂ * (channelMatrix h₂)ᵀ - channelMatrix h₁ * (channelMatrix h₁)ᵀ).PosDef ∧
       wafelErrorTerm 1 1 1 1 B (optMSE 1 1 h₁ ![1, 1] (optimalAlpha G₁ 0)) (optimalAlpha G₁ 0) <
         wafelErrorTerm 1 1 1 1 B (optMSE 1 1 h₂ ![1, 1] (optimalAlpha G₂ 0))
           (optimalAlpha G₂ 0)) := by
  refine ⟨?_, ?_⟩
  · let h : Fin 2 → ℂ := ![1 + Complex.I, 1 + Complex.I]
    let B : Fin 2 → ℕ := ![1, 1]
    let v : Fin 2 → ℝ := ![2, 0]
    let G := costMatrix 1 1 h ![1, 1] 1 1 1 B
    have hG_eq : G = Matrix.of ![![8 / 5, -2 / 5], ![-2 / 5, 8 / 5]] := by
      rw [show G = costMatrix 1 1 h ![1, 1] 1 1 1 B from rfl, costMatrix_def,
        show h = ![1 + Complex.I, 1 + Complex.I] from rfl, mseMatrix_one_one]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [invBatchVec_apply, B] <;> norm_num
    have hG_pd : G.PosDef := costMatrix_posDef 1 one_pos h ![1, 1] 1 1 1
      (fun k ↦ by fin_cases k <;> norm_num [B]) (Or.inl ⟨one_pos, one_ne_zero, Nat.one_pos⟩)
    have hGinv1 : G⁻¹ *ᵥ onesK 2 = ![5 / 6, 5 / 6] := inv_mulVec_of_mulVec hG_pd (by
      rw [hG_eq]; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, onesK_apply] <;> norm_num)
    refine ⟨fun k ↦ by fin_cases k <;> simp, fun lam ↦ ?_, ?_⟩
    · have hHH : channelMatrix h * (channelMatrix h)ᵀ = Matrix.of ![![2, 2], ![2, 2]] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, h] <;> norm_num
      rw [hHH, Matrix.det_fin_two]; simp; ring
    · rw [hGinv1]; simp [dotProduct, Fin.sum_univ_two, onesK_apply]; norm_num [v, B]
  · let h₁ : Fin 2 → ℂ := ![1 + Complex.I, 3 + Complex.I]
    let h₂ : Fin 2 → ℂ := ![4 + Complex.I, 1 + 2 * Complex.I]
    let B : Fin 2 → ℕ := ![1, 100]
    let v₁ : Fin 2 → ℝ := ![2 + Real.sqrt 2, 2 - Real.sqrt 2]
    let v₂ : Fin 2 → ℝ := ![3 + Real.sqrt 2, 3 - Real.sqrt 2]
    let G₁ := costMatrix 1 1 h₁ ![1, 1] 1 1 1 B
    let G₂ := costMatrix 1 1 h₂ ![1, 1] 1 1 1 B
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hHH₁ : channelMatrix h₁ * (channelMatrix h₁)ᵀ = Matrix.of ![![10, 4], ![4, 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h₁] <;> norm_num
    have hHH₂ : channelMatrix h₂ * (channelMatrix h₂)ᵀ = Matrix.of ![![17, 6], ![6, 5]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h₂] <;> norm_num
    have hdiff_pd :
        (channelMatrix h₂ * (channelMatrix h₂)ᵀ -
          channelMatrix h₁ * (channelMatrix h₁)ᵀ).PosDef := by
      rw [hHH₁, hHH₂]
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
        ext i j; fin_cases i <;> fin_cases j <;> simp) fun x hx ↦ ?_
      have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h0; push Not at h0; apply hx; ext i; fin_cases i <;> simp [h0]
      have hval : star x ⬝ᵥ ((Matrix.of ![![17, 6], ![6, 5]] -
          Matrix.of ![![10, 4], ![4, 2]]) *ᵥ x) = 7 * x 0 ^ 2 + 4 * x 0 * x 1 + 3 * x 1 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hval, show (7 : ℝ) * x 0 ^ 2 + 4 * x 0 * x 1 + 3 * x 1 ^ 2 =
          (2 * x 0 + x 1) ^ 2 + 3 * x 0 ^ 2 + 2 * x 1 ^ 2 by ring]
      rcases hne with h0 | h1
      · nlinarith [sq_nonneg (2 * x 0 + x 1), sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
      · nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0), sq_pos_of_ne_zero h1]
    have hA₁ : (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : ℝ) • ((channelMatrix h₁)ᵀ * channelMatrix h₁) = Matrix.of ![![3, 4], ![4, 11]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h₁] <;> norm_num
    have hA₁inv : (Matrix.of ![![3, 4], ![4, 11]] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        Matrix.of ![![11 / 17, -4 / 17], ![-4 / 17, 3 / 17]] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hA₂ : (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (1 : ℝ) • ((channelMatrix h₂)ᵀ * channelMatrix h₂) = Matrix.of ![![18, 6], ![6, 6]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, h₂] <;> norm_num
    have hA₂inv : (Matrix.of ![![18, 6], ![6, 6]] : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ =
        Matrix.of ![![1 / 12, -1 / 12], ![-1 / 12, 1 / 4]] := by
      apply Matrix.inv_eq_right_inv
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hG₁_pd : G₁.PosDef := costMatrix_posDef 1 one_pos h₁ ![1, 1] 1 1 1
      (fun k ↦ by fin_cases k <;> norm_num [B]) (Or.inl ⟨one_pos, one_ne_zero, Nat.one_pos⟩)
    have hG₂_pd : G₂.PosDef := costMatrix_posDef 1 one_pos h₂ ![1, 1] 1 1 1
      (fun k ↦ by fin_cases k <;> norm_num [B]) (Or.inl ⟨one_pos, one_ne_zero, Nat.one_pos⟩)
    have hG₁inv1 : G₁⁻¹ *ᵥ onesK 2 = ![717 / 428, 800 / 107] := inv_mulVec_of_mulVec hG₁_pd (by
      rw [show G₁ = costMatrix 1 1 h₁ ![1, 1] 1 1 1 B from rfl, costMatrix_def, mseMatrix_def,
        hA₁, hA₁inv]
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, invBatchVec_apply,
          B, onesK_apply] <;> norm_num)
    have hG₂inv1 : G₂⁻¹ *ᵥ onesK 2 = ![1236 / 989, 4200 / 989] := inv_mulVec_of_mulVec hG₂_pd (by
      rw [show G₂ = costMatrix 1 1 h₂ ![1, 1] 1 1 1 B from rfl, costMatrix_def, mseMatrix_def,
        hA₂, hA₂inv]
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, invBatchVec_apply,
          B, onesK_apply] <;> norm_num)
    have hB : ∀ k : Fin 2, 0 < B k := fun k ↦ by fin_cases k <;> norm_num [B]
    have hc1 := optimalCost_tau_one 1 one_pos h₁ ![1, 1] 1 1 1 hB (Or.inl ⟨one_pos, one_ne_zero⟩)
    have hc2 := optimalCost_tau_one 1 one_pos h₂ ![1, 1] 1 1 1 hB (Or.inl ⟨one_pos, one_ne_zero⟩)
    rw [costLinear_tau_one] at hc1 hc2
    refine ⟨fun k ↦ by fin_cases k <;> simp, by dsimp [v₁]; linarith,
      by dsimp [v₁]; linarith, by dsimp [v₂]; linarith, by dsimp [v₂]; linarith,
      fun k ↦ by fin_cases k <;> simp <;> linarith, fun lam ↦ ?_, fun lam ↦ ?_, hdiff_pd, ?_⟩
    · rw [hHH₁, Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply, smul_eq_mul,
        mul_one, mul_zero, zero_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hs]; norm_num; ring
    · rw [hHH₂, Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), Matrix.of_apply, smul_eq_mul,
        mul_one, mul_zero, zero_sub, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      ring_nf; rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hs]; norm_num; ring
    · rw [hc1, hc2, hG₁inv1, hG₂inv1]
      simp [dotProduct, Fin.sum_univ_two, onesK_apply]; norm_num

/-! ### Erratum 8: Omitted `- λ * th_i` threshold term in Sections V.A–V.B -/

/-- Counterexample to Sections V.A–V.B `eqs. (582), (593), (638), (648)`: omitting the
`- λ * th₁` and `- λ * th₂` threshold terms from the dual objectives `g₁(λ)` and `g₂(λ)`
violates weak duality against a primal-feasible vector `α = ![1 / 2, 1 / 2]` (`3 / 5 > 1 / 10` for
`g₁` and `3 / 5 > 1 / 2` for `g₂`) and alters the exact derivative (`1 / 2 ≠ 0` and `1 / 10 ≠ 0`),
whereas the repaired `alg1DualObj` and `alg2DualObj` satisfy weak duality and exact
subgradient matching (`line 624`). -/
theorem erratum_omitted_dual_threshold_term :
    let h : Fin 2 → ℂ := ![1 + Complex.I, 1 + Complex.I]
    let σ : Fin 2 → ℝ := ![1, 1]
    let B : Fin 2 → ℕ := ![1, 1]
    let α : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let th1 : ℝ := 1 / 2
    let th2 : ℝ := 1 / 10
    let g1Omitted : ℝ → ℝ := fun lam ↦ (onesK 2 ⬝ᵥ ((alg1Matrix h 1 σ B lam)⁻¹ *ᵥ onesK 2))⁻¹
    let g2Omitted : ℝ → ℝ := fun lam ↦ (onesK 2 ⬝ᵥ ((alg2Matrix h 1 σ B lam)⁻¹ *ᵥ onesK 2))⁻¹
    ∑ k : Fin 2, α k = 1 ∧
      α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) ≤ th1 ∧
      α ⬝ᵥ (mseMatrix h 1 σ *ᵥ α) ≤ th2 ∧
      alg1DualObj h 1 σ B th1 1 ≤ α ⬝ᵥ (mseMatrix h 1 σ *ᵥ α) ∧
      α ⬝ᵥ (mseMatrix h 1 σ *ᵥ α) < g1Omitted 1 ∧
      HasDerivAt g1Omitted (1 / 2) 1 ∧
      dualAlpha (alg1Matrix h 1 σ B 1) ⬝ᵥ
          (Matrix.diagonal (invBatchVec B) *ᵥ dualAlpha (alg1Matrix h 1 σ B 1)) - th1 = 0 ∧
      alg2DualObj h 1 σ B th2 1 ≤ α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) ∧
      α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) < g2Omitted 1 ∧
      HasDerivAt g2Omitted (1 / 10) 1 ∧
      dualAlpha (alg2Matrix h 1 σ B 1) ⬝ᵥ
          (mseMatrix h 1 σ *ᵥ dualAlpha (alg2Matrix h 1 σ B 1)) - th2 = 0 := by
  intro h σ B α th1 th2 g1Omitted g2Omitted
  have hB : ∀ k : Fin 2, 0 < B k := fun k ↦ by fin_cases k <;> norm_num [B]
  have hM : mseMatrix h 1 σ = Matrix.of ![![3 / 5, -2 / 5], ![-2 / 5, 3 / 5]] := mseMatrix_one_one
  have hG_eq : alg1Matrix h 1 σ B 1 = Matrix.of ![![8 / 5, -2 / 5], ![-2 / 5, 8 / 5]] := by
    rw [alg1Matrix_def, hM]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [invBatchVec_apply, B] <;> norm_num
  have hG2_eq : alg2Matrix h 1 σ B 1 = alg1Matrix h 1 σ B 1 := by
    rw [alg2Matrix_def, alg1Matrix_def, one_smul, one_smul, add_comm]
  have hG1_pd : (alg1Matrix h 1 σ B 1).PosDef := alg1Matrix_posDef h one_pos σ hB one_pos
  have hG1_inv1 : (alg1Matrix h 1 σ B 1)⁻¹ *ᵥ onesK 2 = ![5 / 6, 5 / 6] :=
    inv_mulVec_of_mulVec hG1_pd (by
      rw [hG_eq]; ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, onesK_apply] <;> norm_num)
  have hα_sum : ∑ k : Fin 2, α k = 1 := by simp [Fin.sum_univ_two, α]; norm_num
  have hα_quad : α ⬝ᵥ (Matrix.diagonal (invBatchVec B) *ᵥ α) = 1 / 2 := by
    simp [dotProduct, Matrix.mulVec_diagonal, invBatchVec_apply, Fin.sum_univ_two, α, B]; norm_num
  have hα_mse : α ⬝ᵥ (mseMatrix h 1 σ *ᵥ α) = 1 / 10 := by
    rw [hM]; simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, α]; norm_num
  have hd_eq : dualAlpha (alg1Matrix h 1 σ B 1) = α := by
    rw [dualAlpha_def, hG1_inv1]
    ext k; fin_cases k <;> simp [dotProduct, Fin.sum_univ_two, onesK_apply, α] <;> norm_num
  have hd2_eq : dualAlpha (alg2Matrix h 1 σ B 1) = α := by rw [hG2_eq, hd_eq]
  have hd1 := HasDerivAt.add (alg1DualObj_hasDerivAt h one_pos σ hB th1 one_pos)
    ((hasDerivAt_id (1 : ℝ)).mul_const th1)
  have hder1 : dualAlpha (alg1Matrix h 1 σ B 1) ⬝ᵥ
      (Matrix.diagonal (invBatchVec B) *ᵥ dualAlpha (alg1Matrix h 1 σ B 1)) = 1 / 2 := by
    rw [hd_eq, hα_quad]
  have hd2 := HasDerivAt.add (alg2DualObj_hasDerivAt h one_pos σ hB th2 one_pos)
    ((hasDerivAt_id (1 : ℝ)).mul_const th2)
  have hder2 : dualAlpha (alg2Matrix h 1 σ B 1) ⬝ᵥ
      (mseMatrix h 1 σ *ᵥ dualAlpha (alg2Matrix h 1 σ B 1)) = 1 / 10 := by
    rw [hd2_eq, hα_mse]
  refine ⟨hα_sum, by dsimp [th1]; linarith, by dsimp [th2]; linarith,
    alg1_weak_duality h one_pos σ hB th1 one_pos hα_sum (by dsimp [th1]; linarith), ?_, ?_,
    by rw [hder1]; norm_num [th1],
    alg2_weak_duality h one_pos σ hB th2 zero_le_one hα_sum (by dsimp [th2]; linarith), ?_, ?_,
    by rw [hder2]; norm_num [th2]⟩
  · dsimp only [g1Omitted]; rw [hG1_inv1, hα_mse]
    simp [dotProduct, Fin.sum_univ_two, onesK_apply]; norm_num
  · exact (hd1.congr_of_eventuallyEq (Eventually.of_forall fun lam ↦ by
      simp [g1Omitted, alg1DualObj_def])).congr_deriv (by rw [hder1]; ring)
  · dsimp only [g2Omitted]; rw [hG2_eq, hG1_inv1, hα_quad]
    simp [dotProduct, Fin.sum_univ_two, onesK_apply]; norm_num
  · exact (hd2.congr_of_eventuallyEq (Eventually.of_forall fun lam ↦ by
      simp [g2Omitted, alg2DualObj_def])).congr_deriv (by rw [hder2]; ring)

end

end Papers.arxiv_2409_07822
