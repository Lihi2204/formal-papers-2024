module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Fajman, Maciej Maliborski, Maximilian
   Ofner, Todd Oliynyk, Zoe Wyatt, "Phase transition between shock formation and stability in
   cosmological fluids", arXiv:2405.03431 (v1), https://arxiv.org/abs/2405.03431v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_03431.EnergyEstimates
public import Papers.arxiv_2405_03431.EulerBootstrap
public import Papers.arxiv_2405_03431.EulerBootstrapOrder2
public import Papers.arxiv_2405_03431.EulerEnergyDecay
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section III Weighted Energy Closure and Continuity-Bootstrap Improvement

Formalizes the exact time derivative of `linWeightedFluidEnergy2`, the combined energy
differential inequality (`(354)`--`(357)`), the weighted energy differential inequality `(360)`,
and the continuity-bootstrap closure on `[T₀, T]` in Section III of `arXiv:2405.03431v1` under
standard Lean axioms.

## Source correspondence
- Section III, Equations `(354)`--`(363)` of `fluid_instabilities.tex`.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set

/-! ### 1. Private Regularity, Differentiation, and ODE Helpers -/

private lemma cont_slice {S : Set ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (S ×ˢ univ)) {s : ℝ} (hs : s ∈ S) :
    Continuous (g s) :=
  continuousOn_univ.mp (hg.comp (Continuous.continuousOn (Continuous.prodMk_right s))
    (fun _ _ ↦ ⟨hs, mem_univ _⟩))

private lemma joint_cont_from_c3 {wSrc : ℝ → ℝ} {α K : ℝ} {S : Set ℝ} {v L : ℝ → ℝ → ℝ}
    (hsol : IsC3ParameterizedEulerSolOn wSrc α K S v L) :
    ContinuousOn (fun p : ℝ × ℝ ↦ v p.1 p.2) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (v p.1) p.2) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (v p.1)) p.2) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (v p.1))) p.2) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ L p.1 p.2) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (L p.1) p.2) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (L p.1)) p.2) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (deriv (deriv (L p.1))) p.2) (S ×ˢ univ) := by
  rcases (isC3ParameterizedEulerSolOn_iff _ _ _ _ _ _).mp hsol with ⟨-, -, hc, -⟩
  have h0 := hc 0 (by norm_num); have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num); have h3 := hc 3 (by norm_num)
  simp only [iteratedDeriv_zero, iteratedDeriv_succ] at h0 h1 h2 h3
  exact ⟨h0.1, h1.1, h2.1, h3.1, h0.2, h1.2, h2.2, h3.2⟩

private lemma deriv_from_c3 {wSrc : ℝ → ℝ} {α K : ℝ} {S : Set ℝ} {v L : ℝ → ℝ → ℝ}
    (hsol : IsC3ParameterizedEulerSolOn wSrc α K S v L)
    (hden : ∀ t ∈ S, ∀ x, 1 - K * v t x ^ 2 ≠ 0) {t : ℝ} (ht : t ∈ S) (x : ℝ) :
    HasDerivWithinAt (fun s ↦ v s x)
      (eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) S t ∧
    HasDerivWithinAt (fun s ↦ deriv (v s) x) (velRhs1 α K t (wSrc t) (v t x) (deriv (v t) x)
      (deriv (deriv (v t)) x) (deriv (L t) x) (deriv (deriv (L t)) x)) S t ∧
    HasDerivWithinAt (fun s ↦ deriv (deriv (v s)) x) (velRhs2 α K t (wSrc t) (v t x)
      (deriv (v t) x) (deriv (deriv (v t)) x) (deriv (deriv (deriv (v t))) x) (deriv (L t) x)
      (deriv (deriv (L t)) x) (deriv (deriv (deriv (L t))) x)) S t ∧
    HasDerivWithinAt (fun s ↦ L s x)
      (eulerLogRhoRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x)) S t ∧
    HasDerivWithinAt (fun s ↦ deriv (L s) x) (logRhoRhs1 α K t (wSrc t) (v t x) (deriv (v t) x)
      (deriv (deriv (v t)) x) (deriv (L t) x) (deriv (deriv (L t)) x)) S t ∧
    HasDerivWithinAt (fun s ↦ deriv (deriv (L s)) x) (logRhoRhs2 α K t (wSrc t) (v t x)
      (deriv (v t) x) (deriv (deriv (v t)) x) (deriv (deriv (deriv (v t))) x) (deriv (L t) x)
      (deriv (deriv (L t)) x) (deriv (deriv (deriv (L t))) x)) S t := by
  rcases (isC3ParameterizedEulerSolOn_iff _ _ _ _ _ _).mp hsol with ⟨-, hcd, -, hd⟩
  have hsp := spatial_derivs_eulerRhs (wSrc := wSrc) (α := α) (t := t)
    (hcd t ht).1 (hcd t ht).2 (hden t ht)
  have hd0 := hd 0 (by norm_num) t ht x; have hd1 := hd 1 (by norm_num) t ht x
  have hd2 := hd 2 (by norm_num) t ht x
  have h1v := hsp.1 x; have h2v := hsp.2.1 x; have h1L := hsp.2.2.1 x; have h2L := hsp.2.2.2.1 x
  simp only [iteratedDeriv_zero, iteratedDeriv_succ] at hd0 hd1 hd2 h1v h2v h1L h2L
  exact ⟨hd0.1, h1v ▸ hd1.1, h2v ▸ hd2.1, hd0.2, h1L ▸ hd1.2, h2L ▸ hd2.2⟩

private lemma joint_cont_rhs {wSrc : ℝ → ℝ} {α K : ℝ} {S : Set ℝ} {v L : ℝ → ℝ → ℝ}
    (hS_pos : ∀ s ∈ S, 0 < s) (hw_cont : ContinuousOn wSrc S)
    (hden : ∀ s ∈ S, ∀ x, 1 - K * v s x ^ 2 ≠ 0)
    (hsol : IsC3ParameterizedEulerSolOn wSrc α K S v L) :
    ContinuousOn (fun p : ℝ × ℝ ↦ eulerVelRhsWith wSrc α K p.1 (v p.1 p.2)
      (deriv (v p.1) p.2) (deriv (L p.1) p.2)) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ velRhs1 α K p.1 (wSrc p.1) (v p.1 p.2) (deriv (v p.1) p.2)
      (deriv (deriv (v p.1)) p.2) (deriv (L p.1) p.2) (deriv (deriv (L p.1)) p.2)) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ velRhs2 α K p.1 (wSrc p.1) (v p.1 p.2) (deriv (v p.1) p.2)
      (deriv (deriv (v p.1)) p.2) (deriv (deriv (deriv (v p.1))) p.2) (deriv (L p.1) p.2)
      (deriv (deriv (L p.1)) p.2) (deriv (deriv (deriv (L p.1))) p.2)) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ eulerLogRhoRhsWith wSrc α K p.1 (v p.1 p.2)
      (deriv (v p.1) p.2) (deriv (L p.1) p.2)) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ logRhoRhs1 α K p.1 (wSrc p.1) (v p.1 p.2) (deriv (v p.1) p.2)
      (deriv (deriv (v p.1)) p.2) (deriv (L p.1) p.2) (deriv (deriv (L p.1)) p.2)) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ logRhoRhs2 α K p.1 (wSrc p.1) (v p.1 p.2) (deriv (v p.1) p.2)
      (deriv (deriv (v p.1)) p.2) (deriv (deriv (deriv (v p.1))) p.2) (deriv (L p.1) p.2)
      (deriv (deriv (L p.1)) p.2) (deriv (deriv (deriv (L p.1))) p.2)) (S ×ˢ univ) := by
  rcases joint_cont_from_c3 hsol with ⟨cv0, cv1, cv2, cv3, -, cL1, cL2, cL3⟩
  have ct : ContinuousOn (fun p : ℝ × ℝ ↦ p.1) (S ×ˢ univ) := continuousOn_fst
  have ht_ne : ∀ p ∈ S ×ˢ (univ : Set ℝ), p.1 ≠ 0 := fun p hp ↦ (hS_pos p.1 hp.1).ne'
  have ht_inv : ContinuousOn (fun p : ℝ × ℝ ↦ -(α * (1 - 3 * K) / p.1)) (S ×ˢ univ) :=
    (continuousOn_const.div ct ht_ne).fun_neg
  have hr : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-α)) (S ×ˢ univ) :=
    ct.rpow_const (fun p hp ↦ Or.inl (ht_ne p hp))
  have cw : ContinuousOn (fun p : ℝ × ℝ ↦ wSrc p.1) (S ×ˢ univ) :=
    hw_cont.comp ct (fun _ hp ↦ hp.1)
  have hcrK := hr.fun_mul (continuousOn_const (c := K / (1 + K)))
  have hcr1K := hr.fun_neg.fun_mul (continuousOn_const (c := 1 + K))
  clear hw_cont
  have hd1 : ∀ p ∈ S ×ˢ (univ : Set ℝ), 1 - K * v p.1 p.2 ^ 2 ≠ 0 := fun p hp ↦ hden p.1 hp.1 p.2
  have hd2 : ∀ p ∈ S ×ˢ (univ : Set ℝ), (1 - K * v p.1 p.2 ^ 2) ^ 2 ≠ 0 :=
    fun p hp ↦ pow_ne_zero 2 (hd1 p hp)
  have hd3 : ∀ p ∈ S ×ˢ (univ : Set ℝ), (1 - K * v p.1 p.2 ^ 2) ^ 3 ≠ 0 :=
    fun p hp ↦ pow_ne_zero 3 (hd1 p hp)
  have cp : ContinuousOn (fun p ↦ pCoeff K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [pCoeff_apply]; fun_prop (disch := assumption)
  have cp1 : ContinuousOn (fun p ↦ pCoeff₁ K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [pCoeff₁_apply]; fun_prop (disch := assumption)
  have cp2 : ContinuousOn (fun p ↦ pCoeff₂ K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [pCoeff₂_apply]; fun_prop (disch := assumption)
  have ca : ContinuousOn (fun p ↦ aCoeff K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [aCoeff_apply]; fun_prop (disch := assumption)
  have ca1 : ContinuousOn (fun p ↦ aCoeff₁ K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [aCoeff₁_apply]; fun_prop (disch := assumption)
  have ca2 : ContinuousOn (fun p ↦ aCoeff₂ K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [aCoeff₂_apply]; fun_prop (disch := assumption)
  have cb : ContinuousOn (fun p ↦ bCoeff K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [bCoeff_apply]; fun_prop (disch := assumption)
  have cb1 : ContinuousOn (fun p ↦ bCoeff₁ K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [bCoeff₁_apply]; fun_prop (disch := assumption)
  have cb2 : ContinuousOn (fun p ↦ bCoeff₂ K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [bCoeff₂_apply]; fun_prop (disch := assumption)
  have crv : ContinuousOn (fun p ↦ rvCoeff α K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [rvCoeff_apply]; fun_prop (disch := assumption)
  have crv1 : ContinuousOn (fun p ↦ rvCoeff₁ α K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [rvCoeff₁_apply]; fun_prop (disch := assumption)
  have crv2 : ContinuousOn (fun p ↦ rvCoeff₂ α K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [rvCoeff₂_apply]; fun_prop (disch := assumption)
  have crL : ContinuousOn (fun p ↦ rLCoeff α K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [rLCoeff_apply]; fun_prop (disch := assumption)
  have crL1 : ContinuousOn (fun p ↦ rLCoeff₁ α K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [rLCoeff₁_apply]; fun_prop (disch := assumption)
  have crL2 : ContinuousOn (fun p ↦ rLCoeff₂ α K (v p.1 p.2)) (S ×ˢ univ) := by
    simp_rw [rLCoeff₂_apply]; fun_prop (disch := assumption)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [eulerVelRhsWith_eq_coeffs]
    exact (((ht_inv.fun_mul cv0).fun_sub (hr.fun_mul (by fun_prop))).fun_sub
      (hcrK.fun_mul (by fun_prop))).fun_add (cw.fun_mul crv)
  · simp_rw [velRhs1_apply]
    exact (((ht_inv.fun_mul cv1).fun_sub (hr.fun_mul (by fun_prop))).fun_sub
      (hcrK.fun_mul (by fun_prop))).fun_add (cw.fun_mul (by fun_prop))
  · simp_rw [velRhs2_apply]
    exact (((ht_inv.fun_mul cv2).fun_sub (hr.fun_mul (by fun_prop))).fun_sub
      (hcrK.fun_mul (by fun_prop))).fun_add (cw.fun_mul (by fun_prop))
  · simp_rw [eulerLogRhoRhsWith_eq_coeffs]
    exact ((hcr1K.fun_mul (by fun_prop)).fun_sub (hr.fun_mul (by fun_prop))).fun_add
      (cw.fun_mul crL)
  · simp_rw [logRhoRhs1_apply]
    exact ((hcr1K.fun_mul (by fun_prop)).fun_sub (hr.fun_mul (by fun_prop))).fun_add
      (cw.fun_mul (by fun_prop))
  · simp_rw [logRhoRhs2_apply]
    exact ((hcr1K.fun_mul (by fun_prop)).fun_sub (hr.fun_mul (by fun_prop))).fun_add
      (cw.fun_mul (by fun_prop))

private lemma hasDerivWithinAt_half_l2Sq {a b : ℝ} {f f' : ℝ → ℝ → ℝ}
    (hf_c : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc a b ×ˢ univ))
    (hf'_c : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.1 p.2) (Icc a b ×ˢ univ))
    (hf_d : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun τ ↦ f τ x) (f' s x) (Icc a b) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * periodicL2Sq (f s))
      (∫ x in (0 : ℝ)..(2 * Real.pi), f t x * f' t x) (Icc a b) t := by
  have hsub := prod_mono (Subset.rfl : Icc a b ⊆ Icc a b) (subset_univ (Icc (0 : ℝ) (2 * Real.pi)))
  refine (hasDerivWithinAt_integral_two_pi (F' := fun s x ↦ f s x * f' s x) (convex_Icc a b) ht
    (fun s hs ↦ (((cont_slice hf_c hs).fun_pow 2).const_mul (1 / 2 : ℝ)).continuousOn)
    (fun s hs x _ ↦ (((hf_d s hs x).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring))
    ((hf_c.mono hsub).fun_mul (hf'_c.mono hsub))).congr (fun s _ ↦ ?_) ?_ <;>
    rw [periodicL2Sq_apply, ← intervalIntegral.integral_const_mul]

private lemma hasDerivWithinAt_weighted_l2Sq {a b K : ℝ} {u u' g g' : ℝ → ℝ → ℝ}
    (hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a b ×ˢ univ))
    (hu'_c : ContinuousOn (fun p : ℝ × ℝ ↦ u' p.1 p.2) (Icc a b ×ˢ univ))
    (hg_c : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc a b ×ˢ univ))
    (hg'_c : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.1 p.2) (Icc a b ×ˢ univ))
    (hu_d : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun τ ↦ u τ x) (u' s x) (Icc a b) s)
    (hg_d : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun τ ↦ g τ x) (g' s x) (Icc a b) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ (K / (2 * (1 + K) ^ 2)) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - u s x ^ 2) ^ 2 * g s x ^ 2))
      ((K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - u t x ^ 2) ^ 2 * g t x * g' t x) -
        (2 * K / (1 + K) ^ 2) *
          (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - u t x ^ 2) * u t x * u' t x * g t x ^ 2))
      (Icc a b) t := by
  have hsub := prod_mono (Subset.rfl : Icc a b ⊆ Icc a b) (subset_univ (Icc (0 : ℝ) (2 * Real.pi)))
  have := hu_c.mono hsub; have := hu'_c.mono hsub; have := hg_c.mono hsub; have := hg'_c.mono hsub
  refine ((hasDerivWithinAt_integral_two_pi (F' := fun s x ↦ 2 * ((1 - u s x ^ 2) ^ 2 * g s x *
      g' s x) - 4 * ((1 - u s x ^ 2) * u s x * u' s x * g s x ^ 2)) (convex_Icc a b) ht
    (fun s hs ↦ (((continuous_const.fun_sub ((cont_slice hu_c hs).fun_pow 2)).fun_pow 2).fun_mul
      ((cont_slice hg_c hs).fun_pow 2)).continuousOn)
    (fun s hs x _ ↦ (((((hu_d s hs x).pow 2).const_sub 1).pow 2).mul
      ((hg_d s hs x).pow 2)).congr_deriv (by dsimp only [Pi.pow_apply]; ring))
    (by fun_prop)).const_mul (K / (2 * (1 + K) ^ 2))).congr_deriv ?_
  have := cont_slice hu_c ht; have := cont_slice hu'_c ht
  have := cont_slice hg_c ht; have := cont_slice hg'_c ht
  rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun x ↦
        2 * ((1 - u t x ^ 2) ^ 2 * g t x * g' t x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x ↦
        4 * ((1 - u t x ^ 2) * u t x * u' t x * g t x ^ 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  by_cases h1pK : (1 + K) ^ 2 = 0 <;> [simp [h1pK]; (field_simp [h1pK]; ring)]

private lemma hasDerivWithinAt_cross_term {a b α K : ℝ} (ha : 1 ≤ a) {f f' g g' : ℝ → ℝ → ℝ}
    (hf_c : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc a b ×ˢ univ))
    (hf'_c : ContinuousOn (fun p : ℝ × ℝ ↦ f' p.1 p.2) (Icc a b ×ˢ univ))
    (hg_c : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Icc a b ×ˢ univ))
    (hg'_c : ContinuousOn (fun p : ℝ × ℝ ↦ g' p.1 p.2) (Icc a b ×ˢ univ))
    (hf_d : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun τ ↦ f τ x) (f' s x) (Icc a b) s)
    (hg_d : ∀ s ∈ Icc a b, ∀ x, HasDerivWithinAt (fun τ ↦ g τ x) (g' s x) (Icc a b) s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun s ↦ energyCrossCoeff α K * s ^ (-(1 - α)) *
        (∫ x in (0 : ℝ)..(2 * Real.pi), f s x * g s x))
      (-(energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) *
          (∫ x in (0 : ℝ)..(2 * Real.pi), f t x * g t x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi), f' t x * g t x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi), f t x * g' t x))
      (Icc a b) t := by
  have ht_pos : 0 < t := by linarith [ht.1]
  have hsub := prod_mono (Subset.rfl : Icc a b ⊆ Icc a b) (subset_univ (Icc (0 : ℝ) (2 * Real.pi)))
  have := hf_c.mono hsub; have := hf'_c.mono hsub; have := hg_c.mono hsub; have := hg'_c.mono hsub
  refine ((((Real.hasDerivAt_rpow_const (p := -(1 - α)) (Or.inl ht_pos.ne')).hasDerivWithinAt
    (s := Icc a b)).const_mul (energyCrossCoeff α K)).mul
    (hasDerivWithinAt_integral_two_pi (convex_Icc a b) ht
      (fun s hs ↦ ((cont_slice hf_c hs).fun_mul (cont_slice hg_c hs)).continuousOn)
      (fun s hs x _ ↦ (hf_d s hs x).mul (hg_d s hs x)) (by fun_prop))).congr_deriv ?_
  rw [intervalIntegral.integral_add
      (((cont_slice hf'_c ht).fun_mul (cont_slice hg_c ht)).intervalIntegrable _ _)
      (((cont_slice hf_c ht).fun_mul (cont_slice hg'_c ht)).intervalIntegrable _ _),
    Real.rpow_sub ht_pos, Real.rpow_one]; ring

private lemma linWeightedFluidEnergy2_le_one_add_rpow_mul_base {α K t : ℝ} (hα₀ : 0 < α)
    (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (ht1 : 1 ≤ t) {v L : ℝ → ℝ}
    (hv_per : Function.Periodic v (2 * Real.pi)) (hL_per : Function.Periodic L (2 * Real.pi))
    (hv2 : ContDiff ℝ 2 v) (hL2 : ContDiff ℝ 2 L) (hv_half : ∀ x, |v x| ≤ 1 / 2) :
    linWeightedFluidEnergy2 α K t v L ≤
      (1 + (4 / K) * t ^ (-(1 - α))) * baseFluidEnergy2 K v L := by
  have hv1 : ContDiff ℝ 1 v := hv2.of_le (by norm_num)
  have hL1 : ContDiff ℝ 1 L := hL2.of_le (by norm_num)
  have hcv := hv1.continuous; have hcdL := hL1.continuous_deriv (by norm_num)
  have hcddL := ((contDiff_succ_iff_deriv (n := 1)).mp hL2).2.2.continuous_deriv (by norm_num)
  have hwt : ∀ (g : ℝ → ℝ), Continuous g →
      (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - v x ^ 2) ^ 2 * g x ^ 2) ≤ periodicL2Sq g := fun g cg ↦ by
    rw [periodicL2Sq_apply]
    exact intervalIntegral.integral_mono_on Real.two_pi_pos.le
      ((by fun_prop : Continuous fun x ↦ (1 - v x ^ 2) ^ 2 * g x ^ 2).intervalIntegrable _ _)
      ((cg.fun_pow 2).intervalIntegrable _ _) fun x _ ↦ by
        have hsq : v x ^ 2 ≤ 1 / 4 := by have := abs_le.mp (hv_half x); nlinarith
        exact (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (v x)]) (sq_nonneg _)).trans_eq
          (one_mul _)
  have hcomp := periodicL2Sq_comp_le_energy hK₀ hK₁ v L
  have hcross1 : |∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x| ≤
      (4 / K) * baseFluidEnergy2 K v L := by
    rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), v x * deriv L x) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), (v x - periodicMean2Pi v) * deriv L x by
      rw [show (fun x ↦ (v x - periodicMean2Pi v) * deriv L x) =
          fun x ↦ v x * deriv L x - periodicMean2Pi v * deriv L x by ext x; ring,
        intervalIntegral.integral_sub ((hcv.fun_mul hcdL).intervalIntegrable _ _)
          ((continuous_const.fun_mul hcdL).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, integral_deriv_eq_zero_of_periodic hL_per hL1,
        mul_zero, sub_zero]]
    have hp := poincare_periodic_2pi hv_per hv1; rw [← periodicMean2Pi_apply] at hp
    exact (abs_integral_mul_le_periodicL2Norm_mul (hcv.sub continuous_const) hcdL).trans
      ((mul_le_mul_of_nonneg_right (by
        simp only [periodicL2Norm_apply, periodicL2Sq_apply]; exact Real.sqrt_le_sqrt hp)
        (periodicL2Norm_nonneg _)).trans (l2Norm_mul_le_of_sq_le hcomp.1 hcomp.2.2.1))
  have hcross2 := (abs_integral_mul_le_periodicL2Norm_mul (hv1.continuous_deriv (by norm_num))
    hcddL).trans (l2Norm_mul_le_of_sq_le hcomp.1 hcomp.2.2.2)
  have hc_pos : 0 < energyCrossCoeff α K := by
    rw [energyCrossCoeff_apply]; exact div_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have hc_le : energyCrossCoeff α K ≤ 1 / 2 := by
    rw [energyCrossCoeff_apply, div_le_iff₀ (by linarith)]; nlinarith
  have ht_nn : 0 ≤ t ^ (-(1 - α)) := Real.rpow_nonneg (by linarith) _
  have hcr : ∀ I : ℝ, |I| ≤ (4 / K) * baseFluidEnergy2 K v L → energyCrossCoeff α K *
      t ^ (-(1 - α)) * I ≤ (2 / K) * t ^ (-(1 - α)) * baseFluidEnergy2 K v L := fun I hI ↦
    (le_abs_self _).trans (by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hc_pos.le ht_nn)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hc_le ht_nn) hI (abs_nonneg _)
        (by positivity)).trans_eq (by ring))
  rw [linWeightedFluidEnergy2_apply, correctedFluidEnergy_apply, linWeightedFluidEnergy_apply]
  have hK_nn : 0 ≤ K / (2 * (1 + K) ^ 2) := by positivity
  linarith [mul_le_mul_of_nonneg_left (hwt (deriv L) hcdL) hK_nn,
    mul_le_mul_of_nonneg_left (hwt (deriv (deriv L)) hcddL) hK_nn, hcr _ hcross1, hcr _ hcross2,
    show baseFluidEnergy2 K v L = (1 / 2) * periodicL2Sq (deriv v) + (K / (2 * (1 + K) ^ 2)) *
      periodicL2Sq (deriv L) + ((1 / 2) * periodicL2Sq (deriv (deriv v)) + (K / (2 * (1 + K) ^ 2)) *
      periodicL2Sq (deriv (deriv L))) by
      rw [baseFluidEnergy2_apply, baseFluidEnergy_apply, baseFluidEnergy_apply],
    show (1 + (4 / K) * t ^ (-(1 - α))) * baseFluidEnergy2 K v L = baseFluidEnergy2 K v L +
      (2 / K) * t ^ (-(1 - α)) * baseFluidEnergy2 K v L +
      (2 / K) * t ^ (-(1 - α)) * baseFluidEnergy2 K v L by ring]

private lemma upper_bound_of_hasDerivWithinAt_le_rpow {T₀ T γ M : ℝ} (hT₀ : 1 ≤ T₀) (hγ : 0 < γ)
    (hM : 0 ≤ M) {g g' : ℝ → ℝ} (hg : ∀ s ∈ Icc T₀ T, HasDerivWithinAt g (g' s) (Icc T₀ T) s)
    (hg' : ∀ s ∈ Icc T₀ T, g' s ≤ M * s ^ (-1 - γ)) : ∀ t ∈ Icc T₀ T, g t ≤ g T₀ + M / γ := by
  let B : ℝ → ℝ := fun s ↦ g T₀ + (M / γ) * (T₀ ^ (-γ) - s ^ (-γ))
  have h_le := image_le_of_deriv_right_le_deriv_boundary (fun s hs ↦ (hg s hs).continuousWithinAt)
    (fun s hs ↦ (hg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hs))
    (by simp) (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub
      (ContinuousOn.rpow_const continuousOn_id fun s hs ↦ Or.inl (by dsimp; linarith [hs.1])))))
    (fun s hs ↦ ((((Real.hasDerivAt_rpow_const (p := -γ) (Or.inl (by linarith [hs.1]))).const_sub
      (T₀ ^ (-γ))).const_mul (M / γ) |>.const_add (g T₀)).congr_deriv (by
      rw [show -γ - 1 = -1 - γ by ring]; field_simp [hγ.ne'])).hasDerivWithinAt)
    (fun s hs ↦ hg' s (Ico_subset_Icc_self hs))
  intro t ht
  have hT₀_le : T₀ ^ (-γ) ≤ 1 := by
    rw [Real.rpow_neg (by linarith)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow hT₀ hγ.le)
  exact (h_le ht).trans (by
    dsimp [B]; nlinarith [Real.rpow_nonneg (by linarith [ht.1] : 0 ≤ t) (-γ), div_nonneg hM hγ.le])

/-! ### 2. Exact Time Derivative and Combined Energy Differential Inequality -/

/-- Exact time derivative of `linWeightedFluidEnergy2` along a $C^3$ parameterized Euler solution
on `[T₀, T]`, matching the sum of the left-hand sides of `order1_deriv_bound` and
`order2_deriv_bound`. -/
theorem hasDerivWithinAt_linWeightedFluidEnergy2 {wSrc : ℝ → ℝ} {α K T₀ T : ℝ}
    (_hα₀ : 0 < α) (_hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hT₀ : 1 ≤ T₀)
    (hw_cont : ContinuousOn wSrc (Icc T₀ T)) {v L : ℝ → ℝ → ℝ}
    (hsol : IsC3ParameterizedEulerSolOn wSrc α K (Icc T₀ T) v L)
    (hv_half : ∀ s ∈ Icc T₀ T, ∀ x, |v s x| ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc T₀ T) :
    HasDerivWithinAt (fun s ↦ linWeightedFluidEnergy2 α K s (v s) (L s))
      (((∫ x in (0 : ℝ)..(2 * Real.pi), deriv (v t) x * velRhs1 α K t (wSrc t) (v t x)
            (deriv (v t) x) (deriv (deriv (v t)) x) (deriv (L t) x) (deriv (deriv (L t)) x)) +
        (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - v t x ^ 2) ^ 2 * deriv (L t) x *
            logRhoRhs1 α K t (wSrc t) (v t x) (deriv (v t) x) (deriv (deriv (v t)) x)
              (deriv (L t) x) (deriv (deriv (L t)) x)) -
        (2 * K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - v t x ^ 2) * v t x *
            eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x) * deriv (L t) x ^ 2)
        - (energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) *
            (∫ x in (0 : ℝ)..(2 * Real.pi), v t x * deriv (L t) x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi),
            eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x) * deriv (L t) x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi), v t x *
            logRhoRhs1 α K t (wSrc t) (v t x) (deriv (v t) x) (deriv (deriv (v t)) x)
              (deriv (L t) x) (deriv (deriv (L t)) x))) +
      ((∫ x in (0 : ℝ)..(2 * Real.pi), deriv (deriv (v t)) x * velRhs2 α K t (wSrc t) (v t x)
            (deriv (v t) x) (deriv (deriv (v t)) x) (deriv (deriv (deriv (v t))) x) (deriv (L t) x)
            (deriv (deriv (L t)) x) (deriv (deriv (deriv (L t))) x)) +
        (K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - v t x ^ 2) ^ 2 *
            deriv (deriv (L t)) x * logRhoRhs2 α K t (wSrc t) (v t x) (deriv (v t) x)
              (deriv (deriv (v t)) x) (deriv (deriv (deriv (v t))) x) (deriv (L t) x)
              (deriv (deriv (L t)) x) (deriv (deriv (deriv (L t))) x)) -
        (2 * K / (1 + K) ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - v t x ^ 2) * v t x *
            eulerVelRhsWith wSrc α K t (v t x) (deriv (v t) x) (deriv (L t) x) *
              deriv (deriv (L t)) x ^ 2) -
        (energyCrossCoeff α K * (1 - α) * t ^ (-(1 - α)) / t) *
            (∫ x in (0 : ℝ)..(2 * Real.pi), deriv (v t) x * deriv (deriv (L t)) x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi), velRhs1 α K t
            (wSrc t) (v t x) (deriv (v t) x) (deriv (deriv (v t)) x) (deriv (L t) x)
            (deriv (deriv (L t)) x) * deriv (deriv (L t)) x) +
        energyCrossCoeff α K * t ^ (-(1 - α)) * (∫ x in (0 : ℝ)..(2 * Real.pi), deriv (v t) x *
            logRhoRhs2 α K t (wSrc t) (v t x) (deriv (v t) x) (deriv (deriv (v t)) x)
              (deriv (deriv (deriv (v t))) x) (deriv (L t) x) (deriv (deriv (L t)) x)
              (deriv (deriv (deriv (L t))) x)))) (Icc T₀ T) t := by
  have hden : ∀ s ∈ Icc T₀ T, ∀ x, 1 - K * v s x ^ 2 ≠ 0 := fun s hs x ↦ by
    have := abs_le.mp (hv_half s hs x); nlinarith
  rcases joint_cont_from_c3 hsol with ⟨cv0, cv1, cv2, -, -, cL1, cL2, -⟩
  rcases joint_cont_rhs (fun s hs ↦ by linarith [hs.1]) hw_cont hden hsol with
    ⟨cFv, cFv1, cFv2, -, cFL1, cFL2⟩
  have hd := fun (s : ℝ) (hs : s ∈ Icc T₀ T) x ↦ deriv_from_c3 hsol hden hs x
  have h1a := hasDerivWithinAt_half_l2Sq cv1 cFv1 (fun s hs x ↦ (hd s hs x).2.1) ht
  have h1b := hasDerivWithinAt_weighted_l2Sq (K := K) cv0 cFv cL1 cFL1
    (fun s hs x ↦ (hd s hs x).1) (fun s hs x ↦ (hd s hs x).2.2.2.2.1) ht
  have h1c := hasDerivWithinAt_cross_term (α := α) (K := K) hT₀ cv0 cFv cL1 cFL1
    (fun s hs x ↦ (hd s hs x).1) (fun s hs x ↦ (hd s hs x).2.2.2.2.1) ht
  have h2a := hasDerivWithinAt_half_l2Sq cv2 cFv2 (fun s hs x ↦ (hd s hs x).2.2.1) ht
  have h2b := hasDerivWithinAt_weighted_l2Sq (K := K) cv0 cFv cL2 cFL2
    (fun s hs x ↦ (hd s hs x).1) (fun s hs x ↦ (hd s hs x).2.2.2.2.2) ht
  have h2c := hasDerivWithinAt_cross_term (α := α) (K := K) hT₀ cv1 cFv1 cL2 cFL2
    (fun s hs x ↦ (hd s hs x).2.1) (fun s hs x ↦ (hd s hs x).2.2.2.2.2) ht
  refine ((((h1a.add h1b).add h1c).add ((h2a.add h2b).add h2c)).congr
    (fun s _ ↦ ?_) ?_).congr_deriv (by ring) <;>
    simp only [linWeightedFluidEnergy2_apply, correctedFluidEnergy_apply,
      linWeightedFluidEnergy_apply, Pi.add_apply]

/-- Combined Section III energy differential inequality (`\eqref{354}`--`\eqref{357}`) for
`linWeightedFluidEnergy2` along a $C^3$ parameterized Euler solution on `[T₀, T]`. -/
theorem linWeightedFluidEnergy2_deriv_bound {wSrc : ℝ → ℝ} {α K T₀ T : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hT₀ : 1 ≤ T₀)
    (hw_cont : ContinuousOn wSrc (Icc T₀ T)) (hw_bd : ∀ s ∈ Icc T₀ T, |wSrc s| ≤ s ^ (-α))
    {v L : ℝ → ℝ → ℝ} (hsol : IsC3ParameterizedEulerSolOn wSrc α K (Icc T₀ T) v L)
    (hv_half : ∀ s ∈ Icc T₀ T, ∀ x, |v s x| ≤ 1 / 2) {t : ℝ} (ht : t ∈ Icc T₀ T)
    (hsmall : perturbationH2Norm (v t) (L t) + |periodicMean2Pi (v t)| ≤ 1) :
    ∃ dE : ℝ, HasDerivWithinAt (fun s ↦ linWeightedFluidEnergy2 α K s (v s) (L s)) dE
        (Icc T₀ T) t ∧
      dE ≤ -(α * (1 - 3 * K) / t) * baseFluidEnergy2 K (v t) (L t) +
        (1000 * (2 * Real.pi) / K) *
          (t ^ (-(1 - α)) + (|periodicMean2Pi (v t)| + perturbationH2Norm (v t) (L t)) ^ 2) / t *
          baseFluidEnergy2 K (v t) (L t) +
        (1040 * Real.sqrt (2 * Real.pi) / K) * t ^ (-α) *
          (perturbationH2Norm (v t) (L t) + |periodicMean2Pi (v t)|) *
          baseFluidEnergy2 K (v t) (L t) +
        (8 * Real.sqrt (2 * Real.pi)) * t ^ (-α) * |periodicMean2Pi (v t)| ^ 3 := by
  have hsol' := (isC3ParameterizedEulerSolOn_iff _ _ _ _ _ _).mp hsol
  have hper := ((isParameterizedEulerSolutionOn_iff _ _ _ _ _ _).mp hsol'.1).1 t ht
  have hcd := hsol'.2.1 t ht; have ht1 : 1 ≤ t := hT₀.trans ht.1
  exact ⟨_, hasDerivWithinAt_linWeightedFluidEnergy2 hα₀ hα₁ hK₀ hK₁ hT₀ hw_cont hsol hv_half ht,
    (add_le_add (order1_deriv_bound hα₀ hα₁ hK₀ hK₁ ht1 (hw_bd t ht) hper.1 hper.2 hcd.1 hcd.2
        (hv_half t ht) hsmall)
      (order2_deriv_bound hα₀ hα₁ hK₀ hK₁ ht1 (hw_bd t ht) hper.1 hper.2 hcd.1 hcd.2
        (hv_half t ht) hsmall)).trans_eq (by rw [baseFluidEnergy2_apply]; ring)⟩

/-! ### 3. Bootstrap Predicate on `[T₀, T]` and Weighted Energy Differential Inequality `(360)` -/

/-- Bootstrap decay bounds for `perturbationH2Norm` and `|periodicMean2Pi (v t)|` on `[T₀, T]`. -/
def SatisfiesBootstrapBoundsOn (α K δ C₁ C₂ T₀ T : ℝ) (v L : ℝ → ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc T₀ T, perturbationH2Norm (v t) (L t) ≤ C₁ * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
    |periodicMean2Pi (v t)| ≤ C₂ * t ^ (-α * (1 - 3 * K) + δ)
theorem satisfiesBootstrapBoundsOn_def : SatisfiesBootstrapBoundsOn = fun α K δ C₁ C₂ T₀ T v L ↦
    ∀ t ∈ Icc T₀ T, perturbationH2Norm (v t) (L t) ≤ C₁ * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
      |periodicMean2Pi (v t)| ≤ C₂ * t ^ (-α * (1 - 3 * K) + δ) := by rfl
@[simp, grind =] theorem satisfiesBootstrapBoundsOn_iff (α K δ C₁ C₂ T₀ T : ℝ)
    (v L : ℝ → ℝ → ℝ) : SatisfiesBootstrapBoundsOn α K δ C₁ C₂ T₀ T v L ↔
    ∀ t ∈ Icc T₀ T, perturbationH2Norm (v t) (L t) ≤ C₁ * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
      |periodicMean2Pi (v t)| ≤ C₂ * t ^ (-α * (1 - 3 * K) + δ) := by rfl

/-- Explicit time threshold `T₀ ≥ energyCoerciveThreshold α K` absorbing the `t^{-(1-α)}/t`
error term in the weighted energy differential inequality `(360)`. -/
def weightedEnergyThreshold (α K δ : ℝ) : ℝ :=
  max (energyCoerciveThreshold α K) ((48024 / (K * δ)) ^ ((1 - α)⁻¹))
theorem weightedEnergyThreshold_def : weightedEnergyThreshold = fun α K δ ↦
    max (energyCoerciveThreshold α K) ((48024 / (K * δ)) ^ ((1 - α)⁻¹)) := by rfl
@[simp, grind =] theorem weightedEnergyThreshold_apply (α K δ : ℝ) :
    weightedEnergyThreshold α K δ =
      max (energyCoerciveThreshold α K) ((48024 / (K * δ)) ^ ((1 - α)⁻¹)) := by rfl

private lemma bootstrap_pointwise_bounds {α K δ C₁ C₂ t : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hK₀ : 0 < K) (hK₁ : K < 1 / 3) (hδ : IsBootstrapExponent α K δ) (ht1 : 1 ≤ t)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC_le : C₁ + C₂ ≤ 1 / (8 * Real.sqrt (2 * Real.pi)))
    {v L : ℝ → ℝ} (hv_per : Function.Periodic v (2 * Real.pi)) (hv1 : ContDiff ℝ 1 v)
    (hH : perturbationH2Norm v L ≤ C₁ * t ^ (-α * (1 - 3 * K) / 2 + δ))
    (hM : |periodicMean2Pi v| ≤ C₂ * t ^ (-α * (1 - 3 * K) + δ)) :
    perturbationH2Norm v L + |periodicMean2Pi v| ≤ (C₁ + C₂) * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
    perturbationH2Norm v L + |periodicMean2Pi v| ≤ C₁ + C₂ ∧
    perturbationH2Norm v L + |periodicMean2Pi v| ≤ 1 ∧ (∀ x, |v x| ≤ 1 / 4) := by
  rcases (isBootstrapExponent_iff α K δ).mp hδ with ⟨hδ_pos, -, hδ_gap⟩
  have hαK : 0 < α * (1 - 3 * K) := mul_pos hα₀ (by linarith)
  have hsum_t : perturbationH2Norm v L + |periodicMean2Pi v| ≤
      (C₁ + C₂) * t ^ (-α * (1 - 3 * K) / 2 + δ) := by
    linarith [hM.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1
      (by linarith : -α * (1 - 3 * K) + δ ≤ -α * (1 - 3 * K) / 2 + δ)) hC₂)]
  have hsum_C : perturbationH2Norm v L + |periodicMean2Pi v| ≤ C₁ + C₂ :=
    hsum_t.trans ((mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ht1
      (by linarith)).trans_eq (Real.rpow_zero t)) (by linarith)).trans_eq (mul_one _))
  have hrt_ge1 : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have h3 : Real.sqrt (2 * Real.pi) * (C₁ + C₂) ≤ 1 / 8 :=
    (mul_le_mul_of_nonneg_left hC_le (Real.sqrt_nonneg _)).trans_eq (by
      field_simp [(by positivity : Real.sqrt (2 * Real.pi) ≠ 0)])
  refine ⟨hsum_t, hsum_C, hsum_C.trans (by nlinarith), fun x ↦
    (abs_le_mean_add_perturbationH2Norm (L := L) hv_per hv1 x).trans
      ((by nlinarith [abs_nonneg (periodicMean2Pi v), perturbationH2Norm_nonneg v L] :
        _ ≤ Real.sqrt (2 * Real.pi) * (perturbationH2Norm v L + |periodicMean2Pi v|)).trans
        ((mul_le_mul_of_nonneg_left hsum_C (Real.sqrt_nonneg _)).trans (by linarith)))⟩

/-- Weighted energy differential inequality (Equation `(360)` of `fluid_instabilities.tex`):
multiplying `linWeightedFluidEnergy2` by `t ^ (α * (1 - 3 * K) - δ / 2)` absorbs all quadratic
energy error terms for `t ≥ T₀ ≥ weightedEnergyThreshold α K δ` and small `C₁ + C₂`. -/
theorem weighted_linWeightedFluidEnergy2_deriv_bound {wSrc : ℝ → ℝ} {α K δ C₁ C₂ T₀ T : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3)
    (hδ : IsBootstrapExponent α K δ) (hT₀ : weightedEnergyThreshold α K δ ≤ T₀)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC_small : C₁ + C₂ ≤ min (1 / (8 * Real.sqrt (2 * Real.pi))) (K * δ / 33360))
    (hw_cont : ContinuousOn wSrc (Icc T₀ T)) (hw_bd : ∀ s ∈ Icc T₀ T, |wSrc s| ≤ s ^ (-α))
    {v L : ℝ → ℝ → ℝ} (hsol : IsC3ParameterizedEulerSolOn wSrc α K (Icc T₀ T) v L)
    (hboot : SatisfiesBootstrapBoundsOn α K δ C₁ C₂ T₀ T v L) :
    ∃ dW : ℝ → ℝ,
      (∀ t ∈ Icc T₀ T, HasDerivWithinAt
        (fun s ↦ s ^ (α * (1 - 3 * K) - δ / 2) * linWeightedFluidEnergy2 α K s (v s) (L s))
        (dW t) (Icc T₀ T) t) ∧
      (∀ t ∈ Icc T₀ T, dW t ≤
        (8 * Real.sqrt (2 * Real.pi)) * (t ^ (1 - α) / t) *
          t ^ (α * (1 - 3 * K) - δ / 2) * |periodicMean2Pi (v t)| ^ 3) := by
  have hT₀_ge1 : 1 ≤ T₀ := by
    have h : energyCoerciveThreshold α K ≤ T₀ := (le_max_left _ _).trans hT₀
    rw [energyCoerciveThreshold_apply] at h; exact (le_max_left _ _).trans h
  have hsol' := (isC3ParameterizedEulerSolOn_iff _ _ _ _ _ _).mp hsol
  have hv_half : ∀ s ∈ Icc T₀ T, ∀ x, |v s x| ≤ 1 / 2 := fun s hs x ↦ by
    have hper := ((isParameterizedEulerSolutionOn_iff _ _ _ _ _ _).mp hsol'.1).1 s hs
    linarith [(bootstrap_pointwise_bounds hα₀ hα₁ hK₀ hK₁ hδ (hT₀_ge1.trans hs.1) hC₁ hC₂
      (hC_small.trans (min_le_left _ _)) hper.1 ((hsol'.2.1 s hs).1.of_le (by norm_num))
      (hboot s hs).1 (hboot s hs).2).2.2.2 x]
  have hex : ∀ t ∈ Icc T₀ T, ∃ dw : ℝ, HasDerivWithinAt
      (fun s ↦ s ^ (α * (1 - 3 * K) - δ / 2) * linWeightedFluidEnergy2 α K s (v s) (L s))
      dw (Icc T₀ T) t ∧ dw ≤ (8 * Real.sqrt (2 * Real.pi)) * (t ^ (1 - α) / t) *
        t ^ (α * (1 - 3 * K) - δ / 2) * |periodicMean2Pi (v t)| ^ 3 := by
    intro t ht; have ht1 : 1 ≤ t := hT₀_ge1.trans ht.1; have ht_pos : 0 < t := by linarith
    have hper := ((isParameterizedEulerSolutionOn_iff _ _ _ _ _ _).mp hsol'.1).1 t ht
    have hcd := hsol'.2.1 t ht
    rcases bootstrap_pointwise_bounds hα₀ hα₁ hK₀ hK₁ hδ ht1 hC₁ hC₂
      (hC_small.trans (min_le_left _ _)) hper.1 (hcd.1.of_le (by norm_num))
      (hboot t ht).1 (hboot t ht).2 with ⟨hS_t, hS_C, hS_1, -⟩
    rcases linWeightedFluidEnergy2_deriv_bound hα₀ hα₁ hK₀ hK₁ hT₀_ge1 hw_cont hw_bd hsol hv_half
      ht hS_1 with ⟨dE, hdE, hdE_le⟩
    set p : ℝ := α * (1 - 3 * K) - δ / 2; set E₀ := baseFluidEnergy2 K (v t) (L t)
    set S := perturbationH2Norm (v t) (L t) + |periodicMean2Pi (v t)|
    refine ⟨t ^ p * ((p / t) * linWeightedFluidEnergy2 α K t (v t) (L t) + dE),
      (((Real.hasDerivAt_rpow_const (p := p) (Or.inl ht_pos.ne')).hasDerivWithinAt
        (s := Icc T₀ T)).mul hdE).congr_deriv (by rw [Real.rpow_sub ht_pos, Real.rpow_one]; ring),
      ?_⟩
    rcases (isBootstrapExponent_iff α K δ).mp hδ with ⟨hδ_pos, -, hδ_gap⟩
    have hαK : 0 < α * (1 - 3 * K) := mul_pos hα₀ (by linarith)
    have hpE : (p / t) * linWeightedFluidEnergy2 α K t (v t) (L t) ≤
        (p / t) * E₀ + (4 / K) * (t ^ (-(1 - α)) / t) * E₀ := by
      have hp_pos : 0 < p := by dsimp [p]; linarith
      have hE₀_nn := baseFluidEnergy2_nonneg hK₀.le (v t) (L t)
      linarith [mul_le_mul_of_nonneg_left (linWeightedFluidEnergy2_le_one_add_rpow_mul_base hα₀ hα₁
          hK₀ hK₁ ht1 hper.1 hper.2 (hcd.1.of_le (by norm_num)) (hcd.2.of_le (by norm_num))
          (hv_half t ht)) (div_nonneg hp_pos.le ht_pos.le),
        mul_le_mul_of_nonneg_right (show p ≤ 1 by dsimp [p]; nlinarith)
          (by positivity : 0 ≤ (4 / K) * (t ^ (-(1 - α)) / t) * E₀),
        show (p / t) * ((1 + (4 / K) * t ^ (-(1 - α))) * E₀) =
          (p / t) * E₀ + p * ((4 / K) * (t ^ (-(1 - α)) / t) * E₀) by ring]
    have hterm1 : (4 / K + 1000 * (2 * Real.pi) / K) * t ^ (-(1 - α)) ≤ δ / 6 := by
      have h1mα : 0 < 1 - α := sub_pos.mpr hα₁; have hA : 0 < 48024 / (K * δ) := by positivity
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg hA.le _)
        (((le_max_right _ _).trans hT₀).trans ht.1) h1mα.le
      rw [← Real.rpow_mul hA.le, inv_mul_cancel₀ h1mα.ne', Real.rpow_one] at hr
      have ht_neg : t ^ (-(1 - α)) ≤ K * δ / 48024 := by
        rw [Real.rpow_neg ht_pos.le]; exact (inv_anti₀ hA hr).trans_eq (inv_div _ _)
      have hc : 4 / K + 1000 * (2 * Real.pi) / K ≤ 8004 / K := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hK₀.le
      exact (mul_le_mul hc ht_neg (Real.rpow_nonneg ht_pos.le _) (by positivity)).trans
        (by field_simp [hK₀.ne']; linarith)
    have hS_nn : 0 ≤ S := add_nonneg (perturbationH2Norm_nonneg _ _) (abs_nonneg _)
    have hterm2 : (1000 * (2 * Real.pi) / K) * S ^ 2 ≤ (8000 / K) * (C₁ + C₂) :=
      mul_le_mul (div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hK₀.le)
        (by nlinarith [hS_C, hS_1, hS_nn]) (sq_nonneg _) (by positivity)
    have hterm3 : (1040 * Real.sqrt (2 * Real.pi) / K) * (t ^ (1 - α) * S) ≤
        (3120 / K) * (C₁ + C₂) := by
      have hσ3 : Real.sqrt (2 * Real.pi) ≤ 3 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
      have htS : t ^ (1 - α) * S ≤ C₁ + C₂ := by
        have h1 := mul_le_mul_of_nonneg_left hS_t (Real.rpow_nonneg ht_pos.le (1 - α))
        rw [mul_left_comm, ← Real.rpow_add ht_pos] at h1
        exact h1.trans ((mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le ht1
          (by linarith)).trans_eq (Real.rpow_zero t)) (by linarith)).trans_eq (mul_one _))
      exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hK₀.le) htS
        (by positivity) (by positivity)
    have h23 : (11120 / K) * (C₁ + C₂) ≤ δ / 3 := (mul_le_mul_of_nonneg_left
      (hC_small.trans (min_le_right _ _)) (by positivity)).trans_eq (by field_simp [hK₀.ne']; ring)
    have ht_split : t ^ (-α) = t ^ (1 - α) / t := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht_pos]; congr 1; ring
    have hquad := mul_nonpos_of_nonpos_of_nonneg (show ((4 / K + 1000 * (2 * Real.pi) / K) *
        t ^ (-(1 - α)) + (1000 * (2 * Real.pi) / K) * S ^ 2 + (1040 * Real.sqrt (2 * Real.pi) / K) *
          (t ^ (1 - α) * S)) - δ / 2 ≤ 0 by
      linarith [show (8000 / K) * (C₁ + C₂) + (3120 / K) * (C₁ + C₂) = (11120 / K) * (C₁ + C₂) by
        ring]) (div_nonneg (baseFluidEnergy2_nonneg hK₀.le (v t) (L t)) ht_pos.le)
    have hinner : (p / t) * linWeightedFluidEnergy2 α K t (v t) (L t) + dE ≤
        (8 * Real.sqrt (2 * Real.pi)) * (t ^ (1 - α) / t) * |periodicMean2Pi (v t)| ^ 3 := by
      rw [← ht_split]
      linarith [show (p / t) * E₀ + (4 / K) * (t ^ (-(1 - α)) / t) * E₀ + (-(α * (1 - 3 * K) / t) *
          E₀ + (1000 * (2 * Real.pi) / K) * (t ^ (-(1 - α)) + (|periodicMean2Pi (v t)| +
            perturbationH2Norm (v t) (L t)) ^ 2) / t * E₀ + (1040 * Real.sqrt (2 * Real.pi) / K) *
            t ^ (-α) * S * E₀) = (((4 / K + 1000 * (2 * Real.pi) / K) * t ^ (-(1 - α)) +
          (1000 * (2 * Real.pi) / K) * S ^ 2 + (1040 * Real.sqrt (2 * Real.pi) / K) *
            (t ^ (1 - α) * S)) - δ / 2) * (E₀ / t) by rw [ht_split]; dsimp only [p, S]; ring]
    exact (mul_le_mul_of_nonneg_left hinner (Real.rpow_nonneg ht_pos.le p)).trans_eq (by ring)
  choose dW hdW using fun (t : Icc T₀ T) ↦ hex t.1 t.2
  exact ⟨fun s ↦ if hs : s ∈ Icc T₀ T then dW ⟨s, hs⟩ else 0,
    fun t ht ↦ by simpa only [ht, ↓reduceDIte] using (hdW ⟨t, ht⟩).1,
    fun t ht ↦ by simpa only [ht, ↓reduceDIte] using (hdW ⟨t, ht⟩).2⟩

/-! ### 4. Continuity-Bootstrap Closure on `[T₀, T]` -/

private lemma mean_logRho_drift_bound {wSrc : ℝ → ℝ} {α K δ C₁ C₂ T₀ T : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3)
    (hδ : IsBootstrapExponent α K δ) (hT₀ : 1 ≤ T₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC_half : C₁ + C₂ ≤ 1 / (8 * Real.sqrt (2 * Real.pi))) (hC_L : C₁ + C₂ ≤ δ / 4)
    (hw_cont : ContinuousOn wSrc (Icc T₀ T)) (hw_bd : ∀ s ∈ Icc T₀ T, |wSrc s| ≤ s ^ (-α))
    {v L : ℝ → ℝ → ℝ} (hsol : IsC3ParameterizedEulerSolOn wSrc α K (Icc T₀ T) v L)
    (hv_half : ∀ s ∈ Icc T₀ T, ∀ x, |v s x| ≤ 1 / 2)
    (hboot : SatisfiesBootstrapBoundsOn α K δ C₁ C₂ T₀ T v L) :
    ∀ t ∈ Icc T₀ T, |periodicMean2Pi (L t) - periodicMean2Pi (L T₀)| ≤ 1 := by
  rcases (isBootstrapExponent_iff α K δ).mp hδ with ⟨hδ_pos, -, hδ_gap⟩
  have hsol' := (isC3ParameterizedEulerSolOn_iff _ _ _ _ _ _).mp hsol
  have hden : ∀ s ∈ Icc T₀ T, ∀ x, 1 - K * v s x ^ 2 ≠ 0 := fun s hs x ↦ by
    have := abs_le.mp (hv_half s hs x); nlinarith
  rcases joint_cont_from_c3 hsol with ⟨-, -, -, -, cL0, -, -, -⟩
  rcases joint_cont_rhs (fun s hs ↦ by linarith [hs.1]) hw_cont hden hsol with ⟨-, -, -, cFL, -, -⟩
  let FL : ℝ → ℝ → ℝ := fun s x ↦
    eulerLogRhoRhsWith wSrc α K s (v s x) (deriv (v s) x) (deriv (L s) x)
  have hd_mean : ∀ s ∈ Icc T₀ T, HasDerivWithinAt (fun τ ↦ periodicMean2Pi (L τ))
      (periodicMean2Pi (FL s)) (Icc T₀ T) s := fun s hs ↦ by
    simpa only [periodicMean2Pi_apply, FL] using (hasDerivWithinAt_integral_two_pi (convex_Icc T₀ T)
      hs (fun τ hτ ↦ (cont_slice cL0 hτ).continuousOn)
      (fun τ hτ x _ ↦ (deriv_from_c3 hsol hden hτ x).2.2.2.1)
      (cFL.mono (prod_mono Subset.rfl (subset_univ _)))).const_mul (2 * Real.pi)⁻¹
  have hd_bd : ∀ s ∈ Icc T₀ T, |periodicMean2Pi (FL s)| ≤
      (15 * (C₁ + C₂)) * s ^ (-1 - 4 * δ) := fun s hs ↦ by
    have hs1 : 1 ≤ s := hT₀.trans hs.1; have hs_pos : 0 < s := by linarith
    have hper := ((isParameterizedEulerSolutionOn_iff _ _ _ _ _ _).mp hsol'.1).1 s hs
    have hcd := hsol'.2.1 s hs
    have hσ3 : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    have hb := bootstrap_pointwise_bounds hα₀ hα₁ hK₀ hK₁ hδ hs1 hC₁ hC₂ hC_half hper.1
      (hcd.1.of_le (by norm_num)) (hboot s hs).1 (hboot s hs).2
    set B := 3 * (C₁ + C₂) * s ^ (-α * (1 - 3 * K) / 2 + δ)
    have hpt : ∀ x, |FL s x| ≤ 5 * B * s ^ (-α) := fun x ↦ by
      have hrp_nn := Real.rpow_nonneg hs_pos.le (-α * (1 - 3 * K) / 2 + δ)
      have hH_nn := perturbationH2Norm_nonneg (v s) (L s)
      have hvx : |v s x| ≤ B := (abs_le_mean_add_perturbationH2Norm (L := L s) hper.1
        (hcd.1.of_le (by norm_num)) x).trans (by
          dsimp [B]; nlinarith [hb.1, abs_nonneg (periodicMean2Pi (v s))])
      have hdvx : |deriv (v s) x| ≤ B := (abs_deriv_vel_le_perturbationH2Norm (L := L s) hper.1
        (hcd.1.of_le (by norm_num)) x).trans (by dsimp [B]; nlinarith [(hboot s hs).1])
      have hdLx : |deriv (L s) x| ≤ B := (abs_deriv_logRho_le_perturbationH2Norm (v := v s) hper.2
        (hcd.2.of_le (by norm_num)) x).trans (by dsimp [B]; nlinarith [(hboot s hs).1])
      have hh := hv_half s hs x
      rcases pCoeff_bounds hK₀ hK₁ hh with ⟨hp, -, -, -⟩
      rcases aCoeff_bounds hK₀ hK₁ hh with ⟨ha, -, -⟩
      rcases denom_bounds hK₀ hK₁ hh with ⟨-, hd_lo, -, -, -⟩
      have hrL : |rLCoeff α K (v s x)| ≤ |v s x| := by
        rw [rLCoeff_apply, abs_div, abs_mul, abs_of_pos (by linarith : 0 < 1 - K * v s x ^ 2),
          div_le_iff₀ (by linarith), abs_of_pos (mul_pos (mul_pos hα₀ (by linarith)) (by linarith)),
          abs_pow, sq_abs]
        nlinarith [sq_abs (v s x), abs_nonneg (v s x), hh,
          show α * (1 + K) * (1 - 3 * K) ≤ 4 / 3 by nlinarith]
      have hs_rpow : 0 ≤ s ^ (-α) := Real.rpow_nonneg hs_pos.le (-α)
      set a1 := -s ^ (-α) * (1 + K) * (pCoeff K (v s x) * deriv (v s) x)
      set a2 := -s ^ (-α) * (aCoeff K (v s x) * deriv (L s) x)
      set a3 := wSrc s * rLCoeff α K (v s x)
      have t1 : |a1| ≤ 3 * B * s ^ (-α) := by
        dsimp [a1]; rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hs_rpow,
          abs_of_pos (by linarith : 0 < 1 + K)]
        linarith [mul_le_mul (mul_le_mul_of_nonneg_left (show (1 + K) * |pCoeff K (v s x)| ≤ 3 by
            nlinarith [abs_nonneg (pCoeff K (v s x))]) hs_rpow) hdvx (abs_nonneg _) (by positivity),
          show s ^ (-α) * (1 + K) * (|pCoeff K (v s x)| * |deriv (v s) x|) =
            s ^ (-α) * ((1 + K) * |pCoeff K (v s x)|) * |deriv (v s) x| by ring]
      have t2 : |a2| ≤ B * s ^ (-α) := by
        dsimp [a2]; rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hs_rpow]
        linarith [mul_le_mul_of_nonneg_left (mul_le_mul (show |aCoeff K (v s x)| ≤ 1 by linarith)
          hdLx (abs_nonneg _) zero_le_one) hs_rpow]
      have t3 : |a3| ≤ B * s ^ (-α) := by
        dsimp [a3]; rw [abs_mul]
        exact (mul_le_mul (hw_bd s hs) (hrL.trans hvx) (abs_nonneg _) hs_rpow).trans_eq (by ring)
      rw [show FL s x = a1 + a2 + a3 by
        dsimp [FL, a1, a2, a3]; rw [eulerLogRhoRhsWith_eq_coeffs]; ring]
      linarith [abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
    have hint_bd := (intervalIntegral.abs_integral_le_integral_abs (a := 0) (b := 2 * Real.pi)
      (μ := volume) Real.two_pi_pos.le).trans (intervalIntegral.integral_mono_on
        Real.two_pi_pos.le ((cont_slice (g := FL) cFL hs).abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun x _ ↦ hpt x)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_bd
    refine (show |periodicMean2Pi (FL s)| ≤ 5 * B * s ^ (-α) by
      rw [periodicMean2Pi_apply, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
      exact (mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
        (inv_mul_cancel_left₀ Real.two_pi_pos.ne' _)).trans ?_
    rw [show 5 * B * s ^ (-α) = 15 * (C₁ + C₂) * (s ^ (-α * (1 - 3 * K) / 2 + δ) * s ^ (-α)) by
      dsimp [B]; ring, ← Real.rpow_add hs_pos]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs1 (by linarith))
      (by positivity)
  have hpos := upper_bound_of_hasDerivWithinAt_le_rpow hT₀ (by linarith : 0 < 4 * δ)
    (by positivity : 0 ≤ 15 * (C₁ + C₂)) hd_mean (fun s hs ↦ (le_abs_self _).trans (hd_bd s hs))
  have hneg := upper_bound_of_hasDerivWithinAt_le_rpow hT₀ (by linarith : 0 < 4 * δ)
    (by positivity : 0 ≤ 15 * (C₁ + C₂)) (fun s hs ↦ (hd_mean s hs).neg)
    (fun s hs ↦ (neg_le_abs _).trans (hd_bd s hs))
  have hfrac : 15 * (C₁ + C₂) / (4 * δ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  exact fun t ht ↦ abs_le.mpr ⟨by have hn := hneg t ht; dsimp only [Pi.neg_apply] at hn; linarith,
    by linarith [hpos t ht]⟩

/-- Continuity-bootstrap closure theorem on `[T₀, T]` (Section III, Equations `(358)`--`(363)` of
`fluid_instabilities.tex`): for every parameter triple `(α, K, δ)` in the stable decelerated regime
with `IsBootstrapExponent α K δ`, there exist uniform constants `T₀ ≥ energyCoerciveThreshold α K`,
`C₁ > 0`, `C₂ > 0`, and `η₀ > 0` such that any $C^3$ solution on `[T₀, T]` with initial data
`≤ η₀` obeying `SatisfiesBootstrapBoundsOn α K δ C₁ C₂ T₀ T v L` improves both bootstrap constants
by `1 / 2`, satisfies `|v| ≤ 1 / 4`, and keeps
`|periodicMean2Pi (L t) - periodicMean2Pi (L T₀)| ≤ 1`. -/
theorem bootstrap_closure_on_Icc {α K δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K)
    (hK₁ : K < 1 / 3) (hgap : 2 / 3 < (1 - K) * α) (hδ : IsBootstrapExponent α K δ) :
    ∃ T₀ C₁ C₂ η₀ : ℝ,
      energyCoerciveThreshold α K ≤ T₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < η₀ ∧
      C₁ + C₂ ≤ 1 / (8 * Real.sqrt (2 * Real.pi)) ∧
      ∀ (T : ℝ) (_hT : T₀ ≤ T) (wSrc : ℝ → ℝ) (_hw_cont : ContinuousOn wSrc (Icc T₀ T))
        (_hw_bd : ∀ t ∈ Icc T₀ T, |wSrc t| ≤ t ^ (-α)) (v L : ℝ → ℝ → ℝ)
        (_hsol : IsC3ParameterizedEulerSolOn wSrc α K (Icc T₀ T) v L)
        (_hinit : |periodicMean2Pi (v T₀)| + perturbationH2Norm (v T₀) (L T₀) ≤ η₀)
        (_hboot : SatisfiesBootstrapBoundsOn α K δ C₁ C₂ T₀ T v L),
        ∀ t ∈ Icc T₀ T,
          perturbationH2Norm (v t) (L t) ≤ (C₁ / 2) * t ^ (-α * (1 - 3 * K) / 2 + δ) ∧
          |periodicMean2Pi (v t)| ≤ (C₂ / 2) * t ^ (-α * (1 - 3 * K) + δ) ∧
          (∀ x, |v t x| ≤ 1 / 4) ∧
          |periodicMean2Pi (L t) - periodicMean2Pi (L T₀)| ≤ 1 := by
  have hδ_pos : 0 < δ := ((isBootstrapExponent_iff α K δ).mp hδ).1
  set T₀ : ℝ := weightedEnergyThreshold α K δ
  have hT₀_coer : energyCoerciveThreshold α K ≤ T₀ := le_max_left _ _
  have hT₀_ge1 : 1 ≤ T₀ := by
    have h := hT₀_coer; rw [energyCoerciveThreshold_apply] at h; exact (le_max_left _ _).trans h
  have hT₀_pos : 0 < T₀ := by linarith
  set γ : ℝ := α * (1 - 3 * K) - 2 * (1 - α); have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  set Ce : ℝ := 8 * Real.sqrt (2 * Real.pi); set Cm : ℝ := 8 * Real.pi * Real.sqrt (2 * Real.pi)
  have hCe_pos : 0 < Ce := by positivity
  have hCm_pos : 0 < Cm := by positivity
  set AE : ℝ := (32 * (1 + K) ^ 2 / K) * γ⁻¹ * Ce; set AM : ℝ := 40 * Cm / γ
  have hAE_pos : 0 < AE := by positivity
  have hAM_pos : 0 < AM := by positivity
  set C : ℝ := min (1 / (16 * Real.sqrt (2 * Real.pi)))
    (min (K * δ / 66720) (min (1 / (8 * AE)) (min (1 / (4 * AM)) (δ / 8))))
  have hC_pos : 0 < C := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hC_1 : 2 * C ≤ 1 / (8 * Real.sqrt (2 * Real.pi)) := by
    linarith [min_le_left (1 / (16 * Real.sqrt (2 * Real.pi)))
      (min (K * δ / 66720) (min (1 / (8 * AE)) (min (1 / (4 * AM)) (δ / 8)))),
      show 2 * (1 / (16 * Real.sqrt (2 * Real.pi))) = 1 / (8 * Real.sqrt (2 * Real.pi)) by ring]
  have hC_2 : 2 * C ≤ K * δ / 33360 := by
    have : C ≤ K * δ / 66720 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have hC_3 : C ≤ 1 / (8 * AE) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC_4 : C ≤ 1 / (4 * AM) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hC_5 : 2 * C ≤ δ / 4 := by
    have : C ≤ δ / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))); linarith
  have hC_le1 : C ≤ 1 := by
    have hrt : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
    have : 1 / (8 * Real.sqrt (2 * Real.pi)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  set B : ℝ := (24 * (1 + K) ^ 2 / K) * T₀ ^ (α * (1 - 3 * K) - δ / 2)
  have hB_pos : 0 < B := by positivity
  set η₀ : ℝ := min (C / (4 * T₀ ^ (α * (1 - 3 * K)))) (min (C / 4) (C / (8 * B)))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨T₀, C, C, η₀, hT₀_coer, hC_pos, hC_pos, hη₀_pos, by linarith, ?_⟩
  intro T hT wSrc hw_cont hw_bd v L hsol hinit hboot
  rcases weighted_linWeightedFluidEnergy2_deriv_bound hα₀ hα₁ hK₀ hK₁ hδ le_rfl hC_pos.le
    hC_pos.le (le_min (by linarith) (by linarith)) hw_cont hw_bd hsol hboot with ⟨dW, hdW, hdW_le⟩
  have hsol' := (isC3ParameterizedEulerSolOn_iff _ _ _ _ _ _).mp hsol
  have hbase := (isParameterizedEulerSolutionOn_iff _ _ _ _ _ _).mp hsol'.1
  have hv_half : ∀ s ∈ Icc T₀ T, ∀ x, |v s x| ≤ 1 / 2 := fun s hs x ↦ by
    linarith [(bootstrap_pointwise_bounds hα₀ hα₁ hK₀ hK₁ hδ (hT₀_ge1.trans hs.1) hC_pos.le
      hC_pos.le (by linarith) (hbase.1 s hs).1 ((hsol'.2.1 s hs).1.of_le (by norm_num))
      (hboot s hs).1 (hboot s hs).2).2.2.2 x]
  have hdrift := mean_logRho_drift_bound hα₀ hα₁ hK₀ hK₁ hδ hT₀_ge1 hC_pos.le hC_pos.le
    (by linarith) (by linarith) hw_cont hw_bd hsol hv_half hboot
  rcases joint_cont_from_c3 hsol with ⟨cv0, cv1, -, -, -, cL1, -, -⟩
  have hsub := prod_mono (Subset.rfl : Icc T₀ T ⊆ Icc T₀ T)
    (subset_univ (Icc (0 : ℝ) (2 * Real.pi)))
  have hmean_decay := meanVel_decay_of_rescaled_diff_ineq (C := Cm) (C₁ := C) (C₂ := C)
    hT₀_ge1 (by linarith : 2 * (1 - α) < α * (1 - 3 * K)) hCm_pos.le (by linarith)
    (fun s hs ↦ hasDerivWithinAt_rescaledMeanVel hK₀.le (by linarith) (convex_Icc T₀ T)
      (fun τ hτ ↦ by linarith [hτ.1]) hw_cont hsol'.1
      (fun τ hτ ↦ (hsol'.2.1 τ hτ).1.of_le (by norm_num))
      (fun τ hτ ↦ (hsol'.2.1 τ hτ).2.of_le (by norm_num))
      (cv0.mono hsub) (cv1.mono hsub) (cL1.mono hsub) hs)
    (fun s hs ↦ by
      have hs_pos : 0 < s := by linarith [hs.1]
      have hw_mul : |wSrc s * s ^ α| ≤ 1 := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hs_pos α)]
        exact (mul_le_mul_of_nonneg_right (hw_bd s hs) (Real.rpow_nonneg hs_pos.le α)).trans_eq
          (by rw [← Real.rpow_add hs_pos, neg_add_cancel, Real.rpow_zero])
      exact (rescaledMeanVel_cubic_absorption hα₀ hα₁ hK₀ hK₁ hδ (hT₀_ge1.trans hs.1)
        (hbase.1 s hs).1 (hbase.1 s hs).2 ((hsol'.2.1 s hs).1.of_le (by norm_num))
        ((hsol'.2.1 s hs).2.of_le (by norm_num)) (hv_half s hs) hw_mul
        (hboot s hs).1 (hboot s hs).2).2)
  have hE_const : (32 * (1 + K) ^ 2 / K) * (T₀ ^ (α * (1 - 3 * K) - δ / 2) *
      linWeightedFluidEnergy2 α K T₀ (v T₀) (L T₀) + γ⁻¹ * Ce * C ^ 3) ≤ (C / 2) ^ 2 := by
    have hE_T₀ : linWeightedFluidEnergy2 α K T₀ (v T₀) (L T₀) ≤ (3 / 4) * η₀ ^ 2 := by
      have h0 : T₀ ∈ Icc T₀ T := ⟨le_rfl, hT⟩
      have hco := (linWeightedFluidEnergy2_coercive_bounds hα₀ hα₁ hK₀ hK₁ hT₀_coer
        (hbase.1 T₀ h0).1 (hbase.1 T₀ h0).2 ((hsol'.2.1 T₀ h0).1.of_le (by norm_num))
        ((hsol'.2.1 T₀ h0).2.of_le (by norm_num)) (hv_half T₀ h0)).2
      have hH0 := pow_le_pow_left₀ (perturbationH2Norm_nonneg (v T₀) (L T₀))
        (by linarith [abs_nonneg (periodicMean2Pi (v T₀))] :
          perturbationH2Norm (v T₀) (L T₀) ≤ η₀) 2
      linarith [mul_le_mul_of_nonneg_left ((baseFluidEnergy2_equiv_sq_perturbationH2Norm hK₀ (v T₀)
        (L T₀)).2.trans (mul_le_mul_of_nonneg_left hH0 (by norm_num)))
        (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    have h1 : (32 * (1 + K) ^ 2 / K) * (T₀ ^ (α * (1 - 3 * K) - δ / 2) *
        linWeightedFluidEnergy2 α K T₀ (v T₀) (L T₀)) ≤ B * η₀ ^ 2 :=
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_T₀
        (Real.rpow_nonneg hT₀_pos.le _)) (by positivity)).trans_eq (by dsimp [B]; ring)
    have hBη : B * η₀ ≤ C / 8 := (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (min_le_right _ _)) hB_pos.le).trans_eq (by field_simp [hB_pos.ne'])
    have hAEC : AE * C ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_left hC_3 hAE_pos.le).trans_eq (by field_simp [hAE_pos.ne'])
    nlinarith [h1, show B * η₀ ^ 2 = (B * η₀) * η₀ by ring,
      mul_le_mul hBη ((min_le_right _ _).trans (min_le_left _ _)) hη₀_pos.le (by positivity),
      show (32 * (1 + K) ^ 2 / K) * (γ⁻¹ * Ce * C ^ 3) = AE * C * C ^ 2 by dsimp [AE]; ring,
      mul_le_mul_of_nonneg_right hAEC (sq_nonneg C), sq_nonneg C]
  have hM_const : T₀ ^ (α * (1 - 3 * K)) * |periodicMean2Pi (v T₀)| +
      (5 * Cm / γ) * (C + C) ^ 3 ≤ C / 2 := by
    have h1 : T₀ ^ (α * (1 - 3 * K)) * |periodicMean2Pi (v T₀)| ≤ C / 4 :=
      (mul_le_mul_of_nonneg_left ((by linarith [perturbationH2Norm_nonneg (v T₀) (L T₀)] :
        |periodicMean2Pi (v T₀)| ≤ η₀).trans (min_le_left _ _))
        (Real.rpow_nonneg hT₀_pos.le _)).trans_eq
        (by field_simp [(Real.rpow_pos_of_pos hT₀_pos _).ne'])
    have h2 : AM * C ^ 2 ≤ 1 / 4 := (mul_le_mul_of_nonneg_left
      (by nlinarith [hC_pos, hC_le1] : C ^ 2 ≤ C) hAM_pos.le).trans
        ((mul_le_mul_of_nonneg_left hC_4 hAM_pos.le).trans_eq (by field_simp [hAM_pos.ne']))
    nlinarith [mul_le_mul_of_nonneg_right h2 hC_pos.le,
      show (5 * Cm / γ) * (C + C) ^ 3 = AM * C ^ 2 * C by dsimp [AM]; ring]
  intro t ht; have ht1 : 1 ≤ t := hT₀_ge1.trans ht.1
  exact ⟨(perturbationH2Norm_decay_of_linWeighted_energy_and_mean_ineq hα₀ hα₁ hK₀ hK₁ hδ hT₀_coer
      hCe_pos.le hC_pos.le (fun s hs ↦ (hboot s hs).2) hdW hdW_le ht (hbase.1 t ht).1
      (hbase.1 t ht).2 ((hsol'.2.1 t ht).1.of_le (by norm_num))
      ((hsol'.2.1 t ht).2.of_le (by norm_num)) (hv_half t ht)).trans
      (mul_le_mul ((Real.sqrt_le_sqrt hE_const).trans_eq (Real.sqrt_sq (by linarith)))
        (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
        (Real.rpow_nonneg (by linarith) _) (by linarith)),
    (hmean_decay t ht).trans (by
      rw [mul_comm]; exact mul_le_mul hM_const (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
        (Real.rpow_nonneg (by linarith) _) (by linarith)),
    (bootstrap_pointwise_bounds hα₀ hα₁ hK₀ hK₁ hδ ht1 hC_pos.le hC_pos.le (by linarith)
      (hbase.1 t ht).1 ((hsol'.2.1 t ht).1.of_le (by norm_num))
      (hboot t ht).1 (hboot t ht).2).2.2.2, hdrift t ht⟩

end Papers.arxiv_2405_03431
