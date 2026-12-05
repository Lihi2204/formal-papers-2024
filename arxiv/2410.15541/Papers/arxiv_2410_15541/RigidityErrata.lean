module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomohiro Tachi, "A Proper Definition of
   Higher Order Rigidity", arXiv:2410.15541, https://arxiv.org/abs/2410.15541. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15541.OrderRigidity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Counterexamples and Source Discrepancies for `arXiv:2410.15541`

Genuine-carrier counterexamples (`SimpleGraph`, `EuclideanSpace ℝ (Fin d)`) to literal errata in
Tomohiro Tachi, *A Proper Definition of Higher Order Rigidity* (`arXiv:2410.15541`, `v1`):
* `erratum_firstOrder_necessity_false`, `erratum_secondOrder_necessity_false` (lines 189--217);
* `erratum_classicSufficient_zeroDeriv_counterexample` (line 180);
* `erratum_secondOrder_rescaling_counterexample` (216), `erratum_elongation_plus_counterexample`
  (139), `erratum_arclength_normDeriv_counterexample` (149),
  `erratum_littleO_bound_counterexample` (150--151).
-/

@[expose] public section

open scoped ContDiff EuclideanGeometry InnerProductSpace Topology
open Asymptotics Filter MeasureTheory

namespace Papers.arxiv_2410_15541

section FlatSpiralingCurve

/-- Closed two-polynomial family vanishing for `t ≤ 0` and given for `t > 0` by
`exp (-t⁻¹) * (P(t⁻¹) * cos (t⁻¹ ^ 2) + Q(t⁻¹) * sin (t⁻¹ ^ 2))`. -/
noncomputable def spiralAtom (P Q : Polynomial ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    Real.exp (-t⁻¹) * (P.eval t⁻¹ * Real.cos (t⁻¹ ^ 2) + Q.eval t⁻¹ * Real.sin (t⁻¹ ^ 2))

private noncomputable def spiralStepP (P Q : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 * (P - Polynomial.derivative P) - 2 * Polynomial.X ^ 3 * Q

private noncomputable def spiralStepQ (P Q : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 * (Q - Polynomial.derivative Q) + 2 * Polynomial.X ^ 3 * P

private lemma tendsto_poly_mul_exp_neg_atTop (P : Polynomial ℝ) :
    Tendsto (fun u : ℝ ↦ P.eval u * Real.exp (-u)) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => simpa [add_mul] using ihP.add ihQ
  | monomial n a =>
    simpa [Polynomial.eval_monomial, mul_assoc] using
      (tendsto_const_nhds (x := a)).mul (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n)

/-- Every `spiralAtom P Q` tends to `0` as `t → 0`. -/
theorem tendsto_spiralAtom_nhds_zero (P Q : Polynomial ℝ) :
    Tendsto (spiralAtom P Q) (𝓝 0) (𝓝 0) := by
  let B : ℝ → ℝ := fun u ↦ ‖P.eval u * Real.exp (-u)‖ + ‖Q.eval u * Real.exp (-u)‖
  have hB : Tendsto (fun t : ℝ ↦ B t⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa [B] using (((tendsto_poly_mul_exp_neg_atTop P).norm).comp
      tendsto_inv_nhdsGT_zero).add (((tendsto_poly_mul_exp_neg_atTop Q).norm).comp
        tendsto_inv_nhdsGT_zero)
  rw [Metric.tendsto_nhds] at hB ⊢; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hB ε hε)
  refine Eventually.mono (Metric.ball_mem_nhds 0 hδ_pos) fun t ht ↦ ?_
  rw [Real.dist_eq, sub_zero] at ht ⊢
  rcases le_or_gt t 0 with ht0 | ht0
  · simp [spiralAtom, ht0, hε]
  · have hBt : B t⁻¹ < ε := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ B t⁻¹)] using
        hδ ⟨ht0, lt_of_abs_lt ht⟩
    refine lt_of_le_of_lt ?_ hBt
    simp only [spiralAtom, not_le.mpr ht0, ↓reduceIte]
    rw [show Real.exp (-t⁻¹) * (P.eval t⁻¹ * Real.cos (t⁻¹ ^ 2) +
        Q.eval t⁻¹ * Real.sin (t⁻¹ ^ 2)) = (P.eval t⁻¹ * Real.exp (-t⁻¹)) * Real.cos (t⁻¹ ^ 2) +
        (Q.eval t⁻¹ * Real.exp (-t⁻¹)) * Real.sin (t⁻¹ ^ 2) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul, Real.norm_eq_abs]
    · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

private lemma hasDerivAt_spiralAtom (P Q : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (spiralAtom P Q) (spiralAtom (spiralStepP P Q) (spiralStepQ P Q) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [show spiralAtom (spiralStepP P Q) (spiralStepQ P Q) t = 0 by simp [spiralAtom, ht.le]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds ht) fun τ hτ ↦ by simp [spiralAtom, hτ.le])
  · have h0 : spiralAtom P Q 0 = 0 := by simp [spiralAtom]
    rw [show spiralAtom (spiralStepP P Q) (spiralStepQ P Q) 0 = 0 by simp [spiralAtom],
      hasDerivAt_iff_tendsto_slope_zero,
      show (fun τ : ℝ ↦ τ⁻¹ • (spiralAtom P Q (0 + τ) - spiralAtom P Q 0)) =
        spiralAtom (Polynomial.X * P) (Polynomial.X * Q) by
      ext τ; rw [zero_add, h0, sub_zero, smul_eq_mul]
      rcases le_or_gt τ 0 with hτ | hτ
      · simp [spiralAtom, hτ]
      · simp only [spiralAtom, not_le.mpr hτ, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_X]
        ring]
    exact (tendsto_spiralAtom_nhds_zero _ _).mono_left nhdsWithin_le_nhds
  · have heq : spiralAtom P Q =ᶠ[𝓝 t] fun τ : ℝ ↦ Real.exp (-τ⁻¹) *
        (P.eval τ⁻¹ * Real.cos (τ⁻¹ ^ 2) + Q.eval τ⁻¹ * Real.sin (τ⁻¹ ^ 2)) :=
      Eventually.mono (Ioi_mem_nhds ht) fun τ hτ ↦ by simp [spiralAtom, not_le.mpr hτ]
    have hinv := hasDerivAt_inv ht.ne'
    have hexp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ⁻¹)) (Real.exp (-t⁻¹) * (t ^ 2)⁻¹) t := by
      simpa using (hinv.neg).exp
    have hP := (P.hasDerivAt t⁻¹).comp t hinv
    have hQ := (Q.hasDerivAt t⁻¹).comp t hinv
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ⁻¹ ^ 2) (-(2 * t⁻¹ * (t ^ 2)⁻¹)) t := by
      convert hinv.pow 2 using 1; simp
    refine ((hexp.mul ((hP.mul hsq.cos).add (hQ.mul hsq.sin))).congr_of_eventuallyEq
      heq).congr_deriv ?_
    dsimp only [spiralStepP, spiralStepQ]
    simp only [spiralAtom, not_le.mpr ht, ↓reduceIte, Function.comp_apply, Pi.mul_apply,
      Pi.add_apply, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat]
    field_simp [ht.ne']; ring

/-- Every `spiralAtom P Q` is $C^\infty$ on `ℝ`. -/
theorem contDiff_spiralAtom (P Q : Polynomial ℝ) : ContDiff ℝ ∞ (spiralAtom P Q) := by
  rw [contDiff_infty]; intro n
  induction n generalizing P Q with
  | zero =>
    simp only [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_spiralAtom P Q t).continuousAt
  | succ n ih =>
    simp only [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_spiralAtom P Q t).differentiableAt,
      fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
    rw [show deriv (spiralAtom P Q) = spiralAtom (spiralStepP P Q) (spiralStepQ P Q) from
      funext fun t ↦ (hasDerivAt_spiralAtom P Q t).deriv]; exact ih _ _

/-- Flat spiraling $C^\infty$ curve in `ℝ²` vanishing for `t ≤ 0` and orbiting at radius
`exp (-t⁻¹)` with angle `t⁻¹ ^ 2` for `t > 0`. -/
noncomputable def spiralCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if t ≤ 0 then 0 else Real.exp (-t⁻¹) • !₂[Real.cos (t⁻¹ ^ 2), Real.sin (t⁻¹ ^ 2)]

@[simp] theorem spiralCurve_zero : spiralCurve 0 = 0 := by simp [spiralCurve]

theorem spiralCurve_apply_zero (t : ℝ) : spiralCurve t 0 = spiralAtom 1 0 t := by
  rcases le_or_gt t 0 with ht | ht <;> simp [spiralCurve, spiralAtom, ht, not_le.mpr]

theorem spiralCurve_apply_one (t : ℝ) : spiralCurve t 1 = spiralAtom 0 1 t := by
  rcases le_or_gt t 0 with ht | ht <;> simp [spiralCurve, spiralAtom, ht, not_le.mpr]

/-- `spiralCurve` is $C^\infty$ on `ℝ`. -/
theorem contDiff_spiralCurve : ContDiff ℝ ∞ spiralCurve := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  rw [show spiralCurve = fun t ↦ e ![spiralAtom 1 0 t, spiralAtom 0 1 t] by
    ext t i; fin_cases i <;> [exact spiralCurve_apply_zero t; exact spiralCurve_apply_one t]]
  refine e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_); fin_cases i <;> simp [contDiff_spiralAtom]

/-- Euclidean norm of `spiralCurve t` for `t > 0`. -/
theorem norm_spiralCurve {t : ℝ} (ht : 0 < t) : ‖spiralCurve t‖ = Real.exp (-t⁻¹) := by
  simp only [spiralCurve, not_le.mpr ht, ↓reduceIte, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [show ‖!₂[Real.cos (t⁻¹ ^ 2), Real.sin (t⁻¹ ^ 2)]‖ = 1 by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; simp [Real.cos_sq_add_sin_sq], mul_one]

theorem spiralCurve_ne_zero {t : ℝ} (ht : 0 < t) : spiralCurve t ≠ 0 := fun h ↦ by
  have := norm_spiralCurve ht; rw [h, norm_zero] at this; exact (Real.exp_pos (-t⁻¹)).ne this

private lemma deriv_coord {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ ∞ f)
    (i : Fin d) (t : ℝ) : deriv f t i = deriv (fun s ↦ f s i) t :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap
    ).hasFDerivAt.comp_hasDerivAt t
      (hf.differentiable (by simp)).differentiableAt.hasDerivAt).deriv.symm

private lemma deriv_eval {V : Type*} [Fintype V] {d : ℕ} {X : ℝ → V → EuclideanSpace ℝ (Fin d)}
    (hX : ContDiff ℝ ∞ X) (u : V) (t : ℝ) : deriv X t u = deriv (fun s ↦ X s u) t :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin d))
    u).hasFDerivAt.comp_hasDerivAt t
      (hX.differentiable (by simp)).differentiableAt.hasDerivAt).deriv.symm

private lemma norm_deriv_spiralCurve_ge {τ : ℝ} (hτ : 0 < τ) :
    2 * τ⁻¹ ^ 3 * Real.exp (-τ⁻¹) ≤ ‖deriv spiralCurve τ‖ := by
  have hd0 : deriv spiralCurve τ 0 =
      Real.exp (-τ⁻¹) * (τ⁻¹ ^ 2 * Real.cos (τ⁻¹ ^ 2) + 2 * τ⁻¹ ^ 3 * Real.sin (τ⁻¹ ^ 2)) := by
    rw [deriv_coord contDiff_spiralCurve 0 τ, funext spiralCurve_apply_zero,
      (hasDerivAt_spiralAtom 1 0 τ).deriv]
    simp [spiralAtom, spiralStepP, spiralStepQ, not_le.mpr hτ]
  have hd1 : deriv spiralCurve τ 1 =
      Real.exp (-τ⁻¹) * (-2 * τ⁻¹ ^ 3 * Real.cos (τ⁻¹ ^ 2) + τ⁻¹ ^ 2 * Real.sin (τ⁻¹ ^ 2)) := by
    rw [deriv_coord contDiff_spiralCurve 1 τ, funext spiralCurve_apply_one,
      (hasDerivAt_spiralAtom 0 1 τ).deriv]
    simp [spiralAtom, spiralStepP, spiralStepQ, not_le.mpr hτ]
  have hsq : (2 * τ⁻¹ ^ 3 * Real.exp (-τ⁻¹)) ^ 2 ≤ ‖deriv spiralCurve τ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    rw [show (deriv spiralCurve τ).ofLp 0 = deriv spiralCurve τ 0 from rfl,
      show (deriv spiralCurve τ).ofLp 1 = deriv spiralCurve τ 1 from rfl, hd0, hd1]
    nlinarith [sq_nonneg (Real.exp (-τ⁻¹) * τ⁻¹ ^ 2), Real.cos_sq_add_sin_sq (τ⁻¹ ^ 2)]
  exact (abs_of_nonneg (by positivity) : |2 * τ⁻¹ ^ 3 * Real.exp (-τ⁻¹)| = _) ▸
    (abs_le_of_sq_le_sq' hsq (norm_nonneg _)).2

/-- Lower bound on the arclength of `spiralCurve` on `[0, t]` for `t > 0`. -/
theorem spiralArc_ge {t : ℝ} (ht : 0 < t) :
    2 * t⁻¹ * Real.exp (-t⁻¹) ≤ ∫ τ in (0 : ℝ)..t, ‖deriv spiralCurve τ‖ := by
  have hcd : Continuous (deriv spiralCurve) :=
    (contDiff_spiralCurve.fderiv_right (m := ∞) le_rfl).continuous.clm_apply continuous_const
  let F : ℝ → ℝ := fun τ ↦ 2 * τ⁻¹ * Real.exp (-τ⁻¹)
  have hF : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    simpa [F, mul_assoc] using tendsto_const_nhds.mul
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_inv_nhdsGT_zero)
  refine le_of_tendsto (by simpa using tendsto_const_nhds.sub hF)
    (Eventually.mono (Ioo_mem_nhdsGT ht) fun a ha ↦ ?_)
  let g : ℝ → ℝ := fun τ ↦ 2 * (τ⁻¹ ^ 3 - τ⁻¹ ^ 2) * Real.exp (-τ⁻¹)
  have hderiv : ∀ τ ∈ Set.uIcc a t, HasDerivAt F (g τ) τ := fun τ hτ ↦ by
    have hτp : 0 < τ := lt_of_lt_of_le ha.1 ((Set.uIcc_of_le ha.2.le).symm ▸ hτ).1
    have hinv := hasDerivAt_inv hτp.ne'
    refine ((hinv.const_mul 2).mul (by simpa using (hinv.neg).exp)).congr_deriv ?_
    dsimp [g]; field_simp [hτp.ne']; ring
  have hgc : ContinuousOn g (Set.uIcc a t) := by
    rw [Set.uIcc_of_le ha.2.le]; intro τ hτ
    fun_prop (disch := exact (lt_of_lt_of_le ha.1 hτ.1).ne')
  have hm1 : ∫ τ in a..t, g τ ≤ ∫ τ in a..t, ‖deriv spiralCurve τ‖ :=
    intervalIntegral.integral_mono_on ha.2.le hgc.intervalIntegrable
      (hcd.norm.intervalIntegrable a t) fun τ hτ ↦
      (show g τ ≤ 2 * τ⁻¹ ^ 3 * Real.exp (-τ⁻¹) by
        dsimp [g]; linarith [show 0 ≤ 2 * τ⁻¹ ^ 2 * Real.exp (-τ⁻¹) by positivity]).trans
        (norm_deriv_spiralCurve_ge (lt_of_lt_of_le ha.1 hτ.1))
  have hm2 : ∫ τ in a..t, ‖deriv spiralCurve τ‖ ≤ ∫ τ in (0 : ℝ)..t, ‖deriv spiralCurve τ‖ := by
    have h0a : 0 ≤ ∫ τ in (0 : ℝ)..a, ‖deriv spiralCurve τ‖ :=
      intervalIntegral.integral_nonneg ha.1.le fun _ _ ↦ norm_nonneg _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcd.norm.intervalIntegrable 0 a)
      (hcd.norm.intervalIntegrable a t)]; linarith
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hgc.intervalIntegrable]
  exact hm1.trans hm2

end FlatSpiralingCurve

section NecessityCounterexamples

private noncomputable def liftSpiral (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[0, spiralCurve t 0, spiralCurve t 1]

private lemma norm_liftSpiral (t : ℝ) : ‖liftSpiral t‖ = ‖spiralCurve t‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]; simp [liftSpiral]

private lemma contDiff_liftSpiral : ContDiff ℝ ∞ liftSpiral := by
  let e3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  rw [show liftSpiral = fun t ↦ e3 ![0, spiralAtom 1 0 t, spiralAtom 0 1 t] by
    ext t i; fin_cases i <;> [rfl; exact spiralCurve_apply_zero t; exact spiralCurve_apply_one t]]
  refine e3.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_); fin_cases i <;>
    [exact contDiff_const; exact contDiff_spiralAtom 1 0; exact contDiff_spiralAtom 0 1]

private lemma contDiff_liftSpiral_path (x₀ : Fin 5 → EuclideanSpace ℝ (Fin 3)) :
    ContDiff ℝ ∞ (fun t i ↦ if i = 0 then liftSpiral t else x₀ i) :=
  contDiff_pi.mpr fun i ↦ by
    by_cases hi : i = 0 <;>
      [(subst hi; simpa using contDiff_liftSpiral); simpa [hi] using contDiff_const]

private lemma isAdmissible_liftSpiral {x₀ : Fin 5 → EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ 0 = 0)
    {P : Set (Fin 5)} (hP0 : (0 : Fin 5) ∉ P) :
    IsAdmissiblePinnedPath x₀ P (fun t i ↦ if i = 0 then liftSpiral t else x₀ i) := by
  refine ⟨contDiff_liftSpiral_path x₀, ?_, fun u hu t ↦ ?_, ?_⟩
  · funext i; rcases eq_or_ne i 0 with rfl | hi
    · ext j; fin_cases j <;> simp [hx₀, liftSpiral]
    · simp [hi]
  · simp [show u ≠ 0 from fun h ↦ hP0 (h ▸ hu)]
  · filter_upwards [self_mem_nhdsWithin] with t ht_pos heq
    have h0 := congrFun heq 0; simp only [↓reduceIte, hx₀] at h0
    have hn := norm_liftSpiral t; rw [h0, norm_zero, norm_spiralCurve ht_pos] at hn
    exact (Real.exp_pos (-t⁻¹)).ne hn

private lemma arcLength_liftSpiral_ge {x₀ : Fin 5 → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (ht : 0 < t) :
    2 * t⁻¹ * Real.exp (-t⁻¹) ≤
      arcLength (fun τ (i : Fin 5) ↦ if i = 0 then liftSpiral τ else x₀ i) t := by
  let X : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 3) := fun τ i ↦ if i = 0 then liftSpiral τ else x₀ i
  have hX_cd : ContDiff ℝ ∞ X := contDiff_liftSpiral_path x₀
  have hnorm : ∀ τ : ℝ, ‖deriv spiralCurve τ‖ = configNorm (deriv X τ) := fun τ ↦ by
    have hXi : ∀ i : Fin 5, i ≠ 0 → deriv X τ i = 0 := fun i hi ↦ by
      rw [deriv_eval hX_cd i τ, show (fun s ↦ X s i) = fun _ ↦ x₀ i from funext fun _ ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi), deriv_const]
    have hd0 : deriv liftSpiral τ 0 = 0 := by
      rw [deriv_coord contDiff_liftSpiral 0 τ]; exact deriv_const τ 0
    have hd1 : deriv liftSpiral τ 1 = deriv spiralCurve τ 0 := by
      rw [deriv_coord contDiff_liftSpiral 1 τ, deriv_coord contDiff_spiralCurve 0 τ]; rfl
    have hd2 : deriv liftSpiral τ 2 = deriv spiralCurve τ 1 := by
      rw [deriv_coord contDiff_liftSpiral 2 τ, deriv_coord contDiff_spiralCurve 1 τ]; rfl
    rw [← sq_eq_sq₀ (norm_nonneg _) (configNorm_nonneg _), EuclideanSpace.norm_sq_eq,
      configNorm_def, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_five]
    simp only [show deriv X τ 0 = deriv liftSpiral τ from by rw [deriv_eval hX_cd 0 τ]; rfl,
      hXi 1 (by decide), hXi 2 (by decide), hXi 3 (by decide), hXi 4 (by decide), norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    change ‖deriv spiralCurve τ 0‖ ^ 2 + ‖deriv spiralCurve τ 1‖ ^ 2 =
      ‖deriv liftSpiral τ 0‖ ^ 2 + ‖deriv liftSpiral τ 1‖ ^ 2 + ‖deriv liftSpiral τ 2‖ ^ 2
    rw [hd0, hd1, hd2]; simp
  change 2 * t⁻¹ * Real.exp (-t⁻¹) ≤ arcLength X t
  rw [arcLength_def]; simp_rw [← hnorm]; exact spiralArc_ge ht

private lemma isPinnedFrame_of_basis_mem {V : Type*} (x₀ : V → EuclideanSpace ℝ (Fin 3))
    {P : Set V} {a₀ : EuclideanSpace ℝ (Fin 3)} (ha₀ : a₀ ∈ x₀ '' P)
    (he0 : !₂[1, 0, 0] ∈ vectorSpan ℝ (x₀ '' P)) (he1 : !₂[0, 1, 0] ∈ vectorSpan ℝ (x₀ '' P))
    (he2 : !₂[0, 0, 1] ∈ vectorSpan ℝ (x₀ '' P)) : IsPinnedFrame x₀ P := by
  rw [isPinnedFrame_iff]; ext y; simp only [AffineSubspace.mem_top, iff_true]
  have hmem : y -ᵥ a₀ ∈ (affineSpan ℝ (x₀ '' P)).direction := by
    rw [direction_affineSpan, show y -ᵥ a₀ = (y 0 - a₀ 0) • !₂[1, 0, 0] +
      (y 1 - a₀ 1) • !₂[0, 1, 0] + (y 2 - a₀ 2) • !₂[0, 0, 1] by
        ext i; fin_cases i <;> simp [vsub_eq_sub]]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he0)
      (Submodule.smul_mem _ _ he1)) (Submodule.smul_mem _ _ he2)
  simpa using AffineSubspace.vadd_mem_of_mem_direction hmem (mem_affineSpan ℝ ha₀)

private lemma spiral_isLittleO_arcLength (x₀ : Fin 5 → EuclideanSpace ℝ (Fin 3)) :
    (fun t ↦ ‖spiralCurve t‖) =o[𝓝[>] 0]
      arcLength (fun τ (i : Fin 5) ↦ if i = 0 then liftSpiral τ else x₀ i) := by
  let X : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 3) := fun τ i ↦ if i = 0 then liftSpiral τ else x₀ i
  have harc_nn : ∀ {t : ℝ}, 0 < t → 0 ≤ arcLength X t := fun {t} ht ↦
    le_trans (by positivity) (arcLength_liftSpiral_ge ht)
  rw [Asymptotics.isLittleO_iff]; intro c hc
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 * c by positivity)] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (harc_nn ht.1)]
  have hle : ‖spiralCurve t‖ ≤ (t / 2) * arcLength X t := by
    rw [norm_spiralCurve ht.1, show Real.exp (-t⁻¹) = (t / 2) * (2 * t⁻¹ * Real.exp (-t⁻¹)) by
      field_simp [ht.1.ne']]
    exact mul_le_mul_of_nonneg_left (arcLength_liftSpiral_ge ht.1)
      (div_nonneg ht.1.le zero_le_two)
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith [ht.2]) (harc_nn ht.1))

/-- **Erratum (Theorem *First and Second Order*, `n = 1`, lines 189--217)**:
Under Definition 2 (`IsPinnedOrderFlexible`) for general $C^\infty$ paths, $1$-st order
flexibility does not imply the existence of a nontrivial classic $1$-st order flex. -/
theorem erratum_firstOrder_necessity_false :
    ∃ (G : SimpleGraph (Fin 5)) (x₀ : Fin 5 → EuclideanSpace ℝ (Fin 3)) (P : Set (Fin 5)),
      IsPinnedFrame x₀ P ∧ (∀ ⦃u v : Fin 5⦄, G.Adj u v → x₀ u ≠ x₀ v) ∧
        IsPinnedOrderFlexible G x₀ P 1 ∧
        ¬ ∃ ξ : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 3),
          IsClassicOrderFlex G x₀ P 1 ξ ∧ ξ 1 ≠ 0 := by
  let G : SimpleGraph (Fin 5) := ⊤
  let x₀ : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
    ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1], !₂[1, 1, 1]]
  let P : Set (Fin 5) := {k | k ≠ 0}
  have hP (k : Fin 5) (hk : k ≠ 0) : k ∈ P := hk
  have hframe : IsPinnedFrame x₀ P := by
    have hv (k : Fin 5) (hk : k ≠ 0) := vsub_mem_vectorSpan ℝ
      (Set.mem_image_of_mem x₀ (hP k hk)) (Set.mem_image_of_mem x₀ (hP 1 (by decide)))
    have h0m : !₂[1, 0, 0] ∈ vectorSpan ℝ (x₀ '' P) :=
      (show !₂[1, 0, 0] = (-1 / 2 : ℝ) • ((x₀ 2 -ᵥ x₀ 1) + (x₀ 3 -ᵥ x₀ 1) - (x₀ 4 -ᵥ x₀ 1))
        by ext i; fin_cases i <;> simp [x₀]; ring) ▸
      Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.add_mem _ (hv 2 (by decide))
        (hv 3 (by decide))) (hv 4 (by decide)))
    exact isPinnedFrame_of_basis_mem x₀ ⟨1, hP 1 (by decide), rfl⟩ h0m
      ((show !₂[0, 1, 0] = (x₀ 2 -ᵥ x₀ 1) + !₂[1, 0, 0] by ext i; fin_cases i <;> simp [x₀]) ▸
        Submodule.add_mem _ (hv 2 (by decide)) h0m)
      ((show !₂[0, 0, 1] = (x₀ 3 -ᵥ x₀ 1) + !₂[1, 0, 0] by ext i; fin_cases i <;> simp [x₀]) ▸
        Submodule.add_mem _ (hv 3 (by decide)) h0m)
  let X : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 3) := fun t i ↦ if i = 0 then liftSpiral t else x₀ i
  refine ⟨G, x₀, P, hframe, fun u v huv heq ↦ by
      have hc := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p 0, p 1, p 2)) heq
      fin_cases u <;> fin_cases v <;> simp [G, x₀] at huv hc,
    ⟨X, isAdmissible_liftSpiral rfl (fun h ↦ h rfl), fun u v huv ↦ ?_⟩, ?_⟩
  · simp only [pow_one]
    have h0_bound : ∀ w : Fin 5, w ≠ 0 →
        (fun t ↦ edgeSqElongation x₀ 0 w (X t)) =O[𝓝[>] 0] fun t ↦ ‖spiralCurve t‖ :=
      fun w hw ↦ IsBigO.of_bound (2 * ‖x₀ 0 - x₀ w‖ + 1) <| by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _), edgeSqElongation_def,
        show X t 0 - X t w = (x₀ 0 - x₀ w) + liftSpiral t by simp [X, hw, x₀]; abel,
        norm_add_sq_real, show ‖x₀ 0 - x₀ w‖ ^ 2 + 2 * ⟪x₀ 0 - x₀ w, liftSpiral t⟫_ℝ +
          ‖liftSpiral t‖ ^ 2 - ‖x₀ 0 - x₀ w‖ ^ 2 =
          2 * ⟪x₀ 0 - x₀ w, liftSpiral t⟫_ℝ + ‖liftSpiral t‖ ^ 2 by ring]
      have hcs := abs_real_inner_le_norm (x₀ 0 - x₀ w) (liftSpiral t)
      have hlt1 : ‖liftSpiral t‖ ≤ 1 := by
        rw [norm_liftSpiral, norm_spiralCurve ht.1]
        exact Real.exp_le_one_iff.mpr (by linarith [inv_pos.mpr ht.1])
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (sq_nonneg ‖liftSpiral t‖)]
      have hbd : 2 * |⟪x₀ 0 - x₀ w, liftSpiral t⟫_ℝ| + ‖liftSpiral t‖ ^ 2 ≤
          (2 * ‖x₀ 0 - x₀ w‖ + 1) * ‖liftSpiral t‖ := by nlinarith [norm_nonneg (liftSpiral t)]
      simpa [norm_liftSpiral] using hbd
    have hbig : (fun t ↦ edgeSqElongation x₀ u v (X t)) =O[𝓝[>] 0] fun t ↦ ‖spiralCurve t‖ := by
      rcases eq_or_ne u 0 with rfl | hu <;> rcases eq_or_ne v 0 with rfl | hv <;>
        [exact absurd rfl huv; exact h0_bound v hv;
         simpa only [edgeSqElongation_comm x₀ u 0] using h0_bound u hu;
         simpa [edgeSqElongation_def, X, hu, hv] using isBigO_zero _ _]
    exact hbig.trans_isLittleO (spiral_isLittleO_arcLength x₀)
  · rintro ⟨ξ, hflex, h1⟩
    rw [isClassicOrderFlex_one_iff_mem_infinitesimalFlexSubmodule,
      EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff] at hflex
    have h01 := hflex.2.2 0 1 (by decide); have h02 := hflex.2.2 0 2 (by decide)
    have h03 := hflex.2.2 0 3 (by decide)
    simp only [hflex.2.1 1 (hP 1 (by decide)), hflex.2.1 2 (hP 2 (by decide)),
      hflex.2.1 3 (hP 3 (by decide)), sub_zero, x₀, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial] at h01 h02 h03
    have hxi0 : ξ 1 0 = 0 := by ext i; fin_cases i <;> simp_all
    exact h1 (funext fun i ↦ by
      fin_cases i <;> first | exact hxi0 | exact hflex.2.1 _ (hP _ (by decide)))

/-- **Erratum (Theorem *First and Second Order*, `n = 2`, lines 189--217)**:
A collinear two-bar pinned framework in `ℝ³` that is classic `1`-st order flexible and classic
`2`-nd order rigid, yet `2`-nd order flexible along a flat spiraling $C^\infty$ path. -/
theorem erratum_secondOrder_necessity_false :
    ∃ (G : SimpleGraph (Fin 5)) (x₀ : Fin 5 → EuclideanSpace ℝ (Fin 3)) (P : Set (Fin 5)),
      IsPinnedFrame x₀ P ∧ (∀ ⦃u v : Fin 5⦄, G.Adj u v → x₀ u ≠ x₀ v) ∧
        (∃ ξ : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 3),
          IsClassicOrderFlex G x₀ P 1 ξ ∧ ξ 1 ≠ 0) ∧
        (¬ ∃ ξ : ℕ → Fin 5 → EuclideanSpace ℝ (Fin 3),
          IsClassicOrderFlex G x₀ P 2 ξ ∧ ξ 1 ≠ 0) ∧
        IsPinnedOrderFlexible G x₀ P 2 := by
  let G : SimpleGraph (Fin 5) := SimpleGraph.fromRel fun u v ↦ u = 0 ∧ (v = 1 ∨ v = 2)
  let x₀ : Fin 5 → EuclideanSpace ℝ (Fin 3) :=
    ![0, !₂[-1, 0, 0], !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]
  let P : Set (Fin 5) := {k | k ≠ 0}
  have hP (k : Fin 5) (hk : k ≠ 0) : k ∈ P := hk
  have hframe : IsPinnedFrame x₀ P := by
    have hv (k : Fin 5) (hk : k ≠ 0) := vsub_mem_vectorSpan ℝ
      (Set.mem_image_of_mem x₀ (hP k hk)) (Set.mem_image_of_mem x₀ (hP 1 (by decide)))
    have h0m : !₂[1, 0, 0] ∈ vectorSpan ℝ (x₀ '' P) :=
      (show !₂[1, 0, 0] = (1 / 2 : ℝ) • (x₀ 2 -ᵥ x₀ 1) by
        ext i; fin_cases i <;> simp [x₀]; norm_num) ▸ Submodule.smul_mem _ _ (hv 2 (by decide))
    exact isPinnedFrame_of_basis_mem x₀ ⟨1, hP 1 (by decide), rfl⟩ h0m
      ((show !₂[0, 1, 0] = (x₀ 3 -ᵥ x₀ 1) - !₂[1, 0, 0] by ext i; fin_cases i <;> simp [x₀]) ▸
        Submodule.sub_mem _ (hv 3 (by decide)) h0m)
      ((show !₂[0, 0, 1] = (x₀ 4 -ᵥ x₀ 1) - !₂[1, 0, 0] by ext i; fin_cases i <;> simp [x₀]) ▸
        Submodule.sub_mem _ (hv 4 (by decide)) h0m)
  let X : ℝ → Fin 5 → EuclideanSpace ℝ (Fin 3) := fun t i ↦ if i = 0 then liftSpiral t else x₀ i
  refine ⟨G, x₀, P, hframe, fun u v huv heq ↦ by
      have hc := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p 0, p 1, p 2)) heq
      fin_cases u <;> fin_cases v <;> simp [G, x₀] at huv hc, ?_, ?_, ?_⟩
  · let v1 : Fin 5 → EuclideanSpace ℝ (Fin 3) := fun i ↦ if i = 0 then !₂[0, 1, 0] else 0
    refine ⟨fun k ↦ if k = 0 then x₀ else v1, ?_, fun h ↦ ?_⟩
    · rw [isClassicOrderFlex_one_iff_mem_infinitesimalFlexSubmodule,
        EuclideanGeometry.mem_infinitesimalFlexSubmodule_iff]
      refine ⟨rfl, fun u hu ↦ by simp [v1, show u ≠ 0 from hu], fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> simp [G] at huv <;>
          simp [v1, x₀, PiLp.inner_apply, Fin.sum_univ_three]⟩
    · have := congrFun (congrArg WithLp.ofLp (congrFun h 0)) 1; simp [v1] at this
  · rintro ⟨ξ, hflex, h1⟩
    rw [isClassicOrderFlex_iff] at hflex
    have h01 := hflex.2.2 2 (by simp) (by simp [G] : G.Adj 0 1)
    have h02 := hflex.2.2 2 (by simp) (by simp [G] : G.Adj 0 2)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h01 h02
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero,
      tsub_self, show Nat.choose 2 1 = 2 by decide, Nat.cast_ofNat, Nat.reduceSub, hflex.1,
      hflex.2.1 1 (by simp) 1 (hP 1 (by decide)), hflex.2.1 2 (by simp) 1 (hP 1 (by decide)),
      hflex.2.1 1 (by simp) 2 (hP 2 (by decide)), hflex.2.1 2 (by simp) 2 (hP 2 (by decide)),
      real_inner_comm (ξ 2 0)] at h01 h02
    have hadd : 4 * ⟪ξ 1 0, ξ 1 0⟫_ℝ = 0 := by
      have hx : x₀ 0 - x₀ 1 + (x₀ 0 - x₀ 2) = 0 := by ext i; fin_cases i <;> simp [x₀]
      have hin : ⟪ξ 2 0, x₀ 0 - x₀ 1⟫_ℝ + ⟪ξ 2 0, x₀ 0 - x₀ 2⟫_ℝ = 0 := by
        rw [← inner_add_right, hx, inner_zero_right]
      linarith [h01, h02, hin]
    have hnorm0 : ξ 1 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      rw [← real_inner_self_eq_norm_sq]; linarith))
    exact h1 (funext fun i ↦ by
      fin_cases i <;> first | exact hnorm0 | exact hflex.2.1 1 (by simp) _ (hP _ (by decide)))
  · refine ⟨X, isAdmissible_liftSpiral rfl (fun h ↦ h rfl), fun u v huv ↦ ?_⟩
    have ho2 : (fun t ↦ ‖spiralCurve t‖ ^ 2) =o[𝓝[>] 0] fun t ↦ (arcLength X t) ^ 2 := by
      simpa [norm_pow] using (spiral_isLittleO_arcLength x₀).pow (by positivity)
    have heq : ∀ t : ℝ, ‖spiralCurve t‖ ^ 2 = edgeSqElongation x₀ u v (X t) := fun t ↦ by
      fin_cases u <;> fin_cases v <;> simp [G] at huv <;>
        (rw [edgeSqElongation_def, ← norm_liftSpiral];
          simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [X, x₀, liftSpiral];
          ring)
    exact ho2.congr' (Eventually.of_forall heq) EventuallyEq.rfl

end NecessityCounterexamples

section ClassicSufficientAndMinorErrata

/-- **Erratum (Theorem *Classic Sufficient*, line 180)**:
Replacing $\vec{X}^{(1)} \neq \vec{0}$ by $\vec{X}^{(0)} \neq \vec{0}$ fails on pinned `K₄`. -/
theorem erratum_classicSufficient_zeroDeriv_counterexample :
    ∃ (G : SimpleGraph (Fin 4)) (x₀ : Fin 4 → EuclideanSpace ℝ (Fin 3))
      (P : Set (Fin 4)) (ξ : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 3)),
      IsPinnedFrame x₀ P ∧ (∀ ⦃u v : Fin 4⦄, G.Adj u v → x₀ u ≠ x₀ v) ∧
        ξ 0 ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n →
          IsClassicOrderFlex G x₀ P n ξ ∧ IsPinnedOrderRigid G x₀ P n := by
  let G : SimpleGraph (Fin 4) := ⊤
  let x₀ : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![0, !₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 1]]
  let P : Set (Fin 4) := Set.univ
  let ξ : ℕ → Fin 4 → EuclideanSpace ℝ (Fin 3) := fun k ↦ if k = 0 then x₀ else 0
  have hv (k : Fin 4) := vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem x₀ (Set.mem_univ k))
    (Set.mem_image_of_mem x₀ (Set.mem_univ 0))
  refine ⟨G, x₀, P, ξ, isPinnedFrame_of_basis_mem x₀ ⟨0, Set.mem_univ _, rfl⟩
      ((show x₀ 1 -ᵥ x₀ 0 = !₂[1, 0, 0] by ext i; fin_cases i <;> simp [x₀, vsub_eq_sub]) ▸ hv 1)
      ((show x₀ 2 -ᵥ x₀ 0 = !₂[0, 1, 0] by ext i; fin_cases i <;> simp [x₀, vsub_eq_sub]) ▸ hv 2)
      ((show x₀ 3 -ᵥ x₀ 0 = !₂[0, 0, 1] by ext i; fin_cases i <;> simp [x₀, vsub_eq_sub]) ▸ hv 3),
    fun u v huv heq ↦ by
      have hc := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ (p 0, p 1, p 2)) heq
      fin_cases u <;> fin_cases v <;> simp [G, x₀] at huv hc,
    fun h ↦ by have := congrFun (congrArg WithLp.ofLp (congrFun h 1)) 0; simp [ξ, x₀] at this,
    fun n _ ↦ ⟨⟨rfl, fun k hk u _ ↦ ?_, fun k hk u v _ ↦ ?_⟩, ?_⟩⟩
  · simp [ξ, show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega]
  · refine Finset.sum_eq_zero fun a _ ↦ ?_
    rcases eq_or_ne a 0 with rfl | ha0 <;>
      [simp [ξ, show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega]; simp [ξ, ha0]]
  · rintro ⟨X, ⟨_, _, hP, hne⟩, _⟩
    obtain ⟨t, ht⟩ := hne.exists; exact ht (funext fun u ↦ hP u (Set.mem_univ u) t)

/-- **Erratum (Section 3, line 216)**:
For `m = 2` (`2m = 4`), $\rho_2 = \frac{1}{2}\binom{2m}{m}\Delta_{2m}$ fails the classic
second-order flex equation, whereas $\frac{2}{\binom{2m}{m}}\Delta_{2m}$ satisfies it. -/
theorem erratum_secondOrder_rescaling_counterexample :
    ∃ (x₀ Δ₂ Δ₄ : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      x₀ 0 ≠ x₀ 1 ∧
      2 * ⟪x₀ 0 - x₀ 1, Δ₄ 0 - Δ₄ 1⟫_ℝ +
          ((Nat.choose (2 * 2) 2 : ℝ) * ⟪Δ₂ 0 - Δ₂ 1, Δ₂ 0 - Δ₂ 1⟫_ℝ) = 0 ∧
      ¬ IsClassicOrderFlex (⊤ : SimpleGraph (Fin 2)) x₀ ∅ 2
          (fun k ↦ match k with
            | 0 => x₀ | 1 => Δ₂
            | 2 => ((1 / 2 : ℝ) * (Nat.choose (2 * 2) 2 : ℝ)) • Δ₄ | _ => 0) ∧
        IsClassicOrderFlex (⊤ : SimpleGraph (Fin 2)) x₀ ∅ 2
          (fun k ↦ match k with
            | 0 => x₀ | 1 => Δ₂
            | 2 => ((2 : ℝ) / (Nat.choose (2 * 2) 2 : ℝ)) • Δ₄ | _ => 0) := by
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 0, 0], 0]
  let Δ₂ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[0, 1, 0], 0]
  let Δ₄ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[-3, 0, 0], 0]
  have hch : Nat.choose 4 2 = 6 := by decide
  refine ⟨x₀, Δ₂, Δ₄, fun h ↦ by
      have := congrFun (congrArg WithLp.ofLp h) 0; simp [x₀] at this, ?_, ?_, ?_⟩
  · simp [x₀, Δ₂, Δ₄, hch, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  · intro h
    have h2 := h.2.2 2 (by simp) (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h2
    simp [x₀, Δ₂, Δ₄, hch, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h2
    norm_num at h2
  · refine ⟨rfl, fun _ _ _ h ↦ h.elim, fun k hk u v huv ↦ ?_⟩
    have hmem := Finset.mem_Icc.mp hk
    rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
    · fin_cases u <;> fin_cases v <;> simp at huv <;>
        simp [Finset.sum_range_succ, x₀, Δ₂, PiLp.inner_apply, Fin.sum_univ_three]
    · fin_cases u <;> fin_cases v <;> simp at huv <;>
        (simp [Finset.sum_range_succ, x₀, Δ₂, Δ₄, hch, PiLp.inner_apply, Fin.sum_univ_three];
          norm_num)

/-- **Erratum (Section 2, line 139)**:
`(\|\vec{x}_u + \vec{x}_v\| + \ell_{u,v}) d_e` with `+` differs from `edgeSqElongation`,
whereas `(\|\vec{x}_u - \vec{x}_v\| + \ell_{u,v}) d_e = edgeSqElongation`. -/
theorem erratum_elongation_plus_counterexample :
    ∃ (x₀ x : Fin 2 → EuclideanSpace ℝ (Fin 3)),
      x₀ 0 ≠ x₀ 1 ∧
      (‖x 0 + x 1‖ + ‖x₀ 0 - x₀ 1‖) * edgeElongation x₀ 0 1 x ≠
        edgeSqElongation x₀ 0 1 x ∧
      (‖x 0 - x 1‖ + ‖x₀ 0 - x₀ 1‖) * edgeElongation x₀ 0 1 x =
        edgeSqElongation x₀ 0 1 x := by
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[1, 0, 0], !₂[-1, 0, 0]]
  let x : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![!₂[2, 0, 0], !₂[-2, 0, 0]]
  have hx0 : ‖x₀ 0 - x₀ 1‖ = 2 := by rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [x₀]; norm_num
  have hxs : ‖x 0 - x 1‖ = 4 := by rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num),
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [x]; norm_num
  have hxa : ‖x 0 + x 1‖ = 0 := by rw [norm_eq_zero]; ext i; fin_cases i <;> simp [x]
  refine ⟨x₀, x, fun h ↦ by
      have := congrFun (congrArg WithLp.ofLp h) 0; simp [x₀] at this; norm_num at this,
    by rw [edgeElongation_def, edgeSqElongation_def, hxa, hxs, hx0]; norm_num,
    (edgeSqElongation_eq_mul_edgeElongation x₀ 0 1 x).symm⟩

/-- **Erratum (Section 2, line 149)**:
Along circular motion `X t = fun _ ↦ !₂[cos t, sin t]`,
`deriv (fun τ ↦ configNorm (X τ)) t = 0` differs from `configNorm (deriv X t) = 1`. -/
theorem erratum_arclength_normDeriv_counterexample :
    ∃ (X : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2)),
      ContDiff ℝ ∞ X ∧
      (∀ t : ℝ, deriv (fun τ ↦ configNorm (X τ)) t = 0 ∧ configNorm (deriv X t) = 1) := by
  let X : ℝ → Fin 1 → EuclideanSpace ℝ (Fin 2) := fun t _ ↦ !₂[Real.cos t, Real.sin t]
  have hX_cd : ContDiff ℝ ∞ X := by
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
    refine contDiff_pi.mpr fun _ ↦ e.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i <;> [simpa using Real.contDiff_cos; simpa using Real.contDiff_sin]
  refine ⟨X, hX_cd, fun t ↦ ⟨?_, ?_⟩⟩
  · rw [show (fun τ ↦ configNorm (X τ)) = fun _ ↦ (1 : ℝ) by
      ext τ; rw [← sq_eq_sq₀ (configNorm_nonneg _) zero_le_one, one_pow, configNorm_def]
      simp [PiLp.norm_sq_eq_of_L2, X, Fin.sum_univ_two, Real.cos_sq_add_sin_sq], deriv_const]
  · have hdX : deriv X t = fun _ ↦ !₂[-Real.sin t, Real.cos t] := by
      ext i j; rw [deriv_eval hX_cd i t, deriv_coord (contDiff_pi.mp hX_cd i) j t]
      fin_cases j <;> [exact (Real.hasDerivAt_cos t).deriv; exact (Real.hasDerivAt_sin t).deriv]
    rw [← sq_eq_sq₀ (configNorm_nonneg _) zero_le_one, one_pow, hdX, configNorm_def]
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.sin_sq_add_cos_sq]

/-- **Erratum (Section 2, footnote 1, lines 150--151)**:
`f(t) = t ^ 2` satisfies `f =o[𝓝[>] 0] (fun t ↦ t)`, yet `|t| ≤ k * |t ^ 2|` fails for `k > 0`. -/
theorem erratum_littleO_bound_counterexample :
    ((fun t : ℝ ↦ t ^ 2) =o[𝓝[>] 0] fun t : ℝ ↦ t) ∧
      ∀ k : ℝ, 0 < k → ¬ (∀ᶠ t in 𝓝[>] 0, |t| ≤ k * |t ^ 2|) := by
  refine ⟨?_, fun k hk hev ↦ ?_⟩
  · refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Ioo_mem_nhdsGT hc] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1, abs_of_nonneg (sq_nonneg t)]
    nlinarith [ht.1, ht.2]
  · obtain ⟨t, ht_le, ht_pos, ht_lt⟩ := (hev.and (Ioo_mem_nhdsGT (inv_pos.mpr hk))).exists
    rw [abs_of_pos ht_pos, abs_of_pos (sq_pos_of_pos ht_pos)] at ht_le
    linarith [(mul_lt_mul_of_pos_left ht_lt hk).trans_eq (mul_inv_cancel₀ hk.ne'),
      le_of_mul_le_mul_left (by linarith : t * 1 ≤ t * (k * t)) ht_pos]

end ClassicSufficientAndMinorErrata

end Papers.arxiv_2410_15541
