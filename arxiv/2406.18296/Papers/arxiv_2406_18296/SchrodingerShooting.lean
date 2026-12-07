module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Sławińska, "Kink-kink solutions
   in BPS impurity models", arXiv:2406.18296 (v2), https://arxiv.org/abs/2406.18296. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2406_18296.SturmSpectral

import PaperLib.Analysis.ODE.Sturm
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Linear Schrödinger IVP and Multi-Mode Shooting

Formalizes global well-posedness, parametric continuity, and Sturm shooting of arbitrarily many
distinct odd `L²` bound states in symmetric deep potential wells for Section 3.2 of
*Kink-kink solutions in BPS impurity models* (`arXiv:2406.18296v2`):
1. Global linear IVP `schrodingerIVP` via `TauCeti.dysonSeriesLeft`, uniqueness, odd symmetry,
   and uniform continuity in spectral parameter `E`.
2. Multi-mode shooting (`exists_distinct_odd_eigenmodes_of_well`).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_18296

open Filter MeasureTheory Set
open scoped ContDiff Topology

private lemma hasDerivAt_of_two' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (hf.differentiable (by norm_num) x).hasDerivAt

private lemma contDiff_one_deriv_of_two' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f by norm_num; exact hf)).2.2

private lemma hasDerivAt_deriv_of_two' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((contDiff_one_deriv_of_two' hf).differentiable (by norm_num) x).hasDerivAt

private lemma continuous_deriv_of_two' {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv f) := hf.continuous_deriv (by norm_num)

private lemma isSturmLiouvilleSolOn_of_schrodingerOp' {V η : ℝ → ℝ} {lam : ℝ} {S : Set ℝ}
    (hη : ContDiff ℝ 2 η) (hsol : ∀ x ∈ S, ODE.schrodingerOp V η x = lam * η x) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ lam - V t) η (deriv η) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro t ht
  have heq := hsol t ht; rw [ODE.schrodingerOp_apply] at heq
  exact ⟨zero_lt_one, by simpa using (hasDerivAt_of_two' hη t).hasDerivWithinAt,
    (show deriv (deriv η) t = -((lam - V t) * η t) by linarith) ▸
      (hasDerivAt_deriv_of_two' hη t).hasDerivWithinAt⟩

private lemma eq_zero_on_of_schrodingerOp' {V η : ℝ → ℝ} {lam a b x₀ : ℝ} (hV : Continuous V)
    (hη : ContDiff ℝ 2 η) (hsol : ∀ t ∈ Icc a b, ODE.schrodingerOp V η t = lam * η t)
    (hx₀ : x₀ ∈ Icc a b) (h0 : η x₀ = 0) (h0' : deriv η x₀ = 0) : ∀ t ∈ Icc a b, η t = 0 :=
  fun t ht ↦ (ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
    (continuous_const.sub hV).continuousOn (isSturmLiouvilleSolOn_of_schrodingerOp' hη hsol)
    hx₀ h0 h0' t ht).1

private lemma eq_zero_of_schrodingerOp_eq' {V η : ℝ → ℝ} {lam x₀ : ℝ} (hV : Continuous V)
    (hη : ContDiff ℝ 2 η) (hsol : ∀ x, ODE.schrodingerOp V η x = lam * η x)
    (h0 : η x₀ = 0) (h0' : deriv η x₀ = 0) : ∀ x, η x = 0 := fun x ↦
  eq_zero_on_of_schrodingerOp' hV hη (fun t _ ↦ hsol t) ⟨min_le_right x x₀, le_max_right x x₀⟩
    h0 h0' x ⟨min_le_left x x₀, le_max_left x x₀⟩

private lemma nontrivial_on_Icc_of_deriv_zero_ne' {ψ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hψ : ContDiff ℝ 2 ψ) (hdψa : deriv ψ a ≠ 0) : ∃ t ∈ Icc a b, ψ t ≠ 0 := by
  by_contra hall; push Not at hall
  have hd : HasDerivWithinAt ψ (deriv ψ a) (Ici a) a := (hasDerivAt_of_two' hψ a).hasDerivWithinAt
  have hd0 : HasDerivWithinAt ψ 0 (Ici a) a :=
    ((hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr_of_mem (fun t ht ↦ hall t ht)
      (left_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
  exact hdψa ((hd.derivWithin (uniqueDiffWithinAt_Ici a)).symm.trans
    (hd0.derivWithin (uniqueDiffWithinAt_Ici a)))

/-! ### 1. Global Linear Schrödinger IVP and Parametric Dependence -/

private noncomputable def schrodingerCLM (V : ℝ → ℝ) (E t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) +
    (V t - E) • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ))

private lemma continuous_schrodingerCLM {V : ℝ → ℝ} (hV : Continuous V) (E : ℝ) :
    Continuous (schrodingerCLM V E) :=
  continuous_const.add ((hV.sub continuous_const).smul continuous_const)

private lemma schrodingerCLM_apply (V : ℝ → ℝ) (E t : ℝ) (p : ℝ × ℝ) :
    schrodingerCLM V E t p = (p.2, (V t - E) * p.1) := by ext <;> simp [schrodingerCLM]

/-- Global solution of `-u'' + V(x) u = E u` with `u(0) = 0`, `u'(0) = 1`. -/
noncomputable def schrodingerIVP (V : ℝ → ℝ) (E x : ℝ) : ℝ :=
  (TauCeti.dysonSeriesLeft (schrodingerCLM V E) x (0, 1)).1

/-- Initial value `schrodingerIVP V E 0 = 0`. -/
@[simp]
theorem schrodingerIVP_zero (V : ℝ → ℝ) (E : ℝ) : schrodingerIVP V E 0 = 0 := by
  simp [schrodingerIVP, TauCeti.dysonSeriesLeft_zero]

private lemma hasDerivAt_schrodingerPair {V : ℝ → ℝ} (hV : Continuous V) (E x : ℝ) :
    HasDerivAt (fun t ↦ TauCeti.dysonSeriesLeft (schrodingerCLM V E) t (0, 1))
      (schrodingerCLM V E x (TauCeti.dysonSeriesLeft (schrodingerCLM V E) x (0, 1))) x := by
  have heq : (fun t ↦ TauCeti.dysonSeriesLeft (schrodingerCLM V E) t (0, 1)) =
      fun t ↦ TauCeti.linearPropagator (schrodingerCLM V E) t 0 (0, 1) :=
    funext fun t ↦ by rw [TauCeti.linearPropagator_zero_right]
  rw [heq]; simpa only [TauCeti.linearPropagator_zero_right] using
    TauCeti.hasDerivAt_linearPropagator_apply (continuous_schrodingerCLM hV E) 0 (0, 1) x

private lemma hasDerivAt_schrodingerIVP_pair {V : ℝ → ℝ} (hV : Continuous V) (E x : ℝ) :
    HasDerivAt (schrodingerIVP V E)
      (TauCeti.dysonSeriesLeft (schrodingerCLM V E) x (0, 1)).2 x :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_schrodingerPair hV E x)).congr_deriv (by simp [schrodingerCLM_apply])

/-- First-derivative relation for `schrodingerIVP`. -/
theorem hasDerivAt_schrodingerIVP {V : ℝ → ℝ} (hV : Continuous V) (E x : ℝ) :
    HasDerivAt (schrodingerIVP V E) (deriv (schrodingerIVP V E) x) x :=
  (hasDerivAt_schrodingerIVP_pair hV E x).deriv ▸ hasDerivAt_schrodingerIVP_pair hV E x

/-- Initial derivative `deriv (schrodingerIVP V E) 0 = 1`. -/
@[simp]
theorem deriv_schrodingerIVP_zero {V : ℝ → ℝ} (hV : Continuous V) (E : ℝ) :
    deriv (schrodingerIVP V E) 0 = 1 := by
  rw [(hasDerivAt_schrodingerIVP_pair hV E 0).deriv, TauCeti.dysonSeriesLeft_zero]; rfl

/-- Second-derivative relation for `schrodingerIVP`. -/
theorem hasDerivAt_deriv_schrodingerIVP {V : ℝ → ℝ} (hV : Continuous V) (E x : ℝ) :
    HasDerivAt (deriv (schrodingerIVP V E)) ((V x - E) * schrodingerIVP V E x) x := by
  rw [show deriv (schrodingerIVP V E) =
      fun t ↦ (TauCeti.dysonSeriesLeft (schrodingerCLM V E) t (0, 1)).2 from
    funext fun t ↦ (hasDerivAt_schrodingerIVP_pair hV E t).deriv]
  exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_schrodingerPair hV E x)).congr_deriv
    (by simp [schrodingerIVP, schrodingerCLM_apply])

/-- Global `C²` regularity of `schrodingerIVP V E` for continuous `V`. -/
theorem contDiff_schrodingerIVP {V : ℝ → ℝ} (hV : Continuous V) (E : ℝ) :
    ContDiff ℝ 2 (schrodingerIVP V E) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_schrodingerIVP hV E x).differentiableAt, by simp, ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_deriv_schrodingerIVP hV E x).differentiableAt, ?_⟩
  rw [show deriv (deriv (schrodingerIVP V E)) = fun x ↦ (V x - E) * schrodingerIVP V E x from
    funext fun x ↦ (hasDerivAt_deriv_schrodingerIVP hV E x).deriv]
  exact (hV.sub continuous_const).mul
    (Differentiable.continuous fun x ↦ (hasDerivAt_schrodingerIVP hV E x).differentiableAt)

/-- `schrodingerIVP V E` solves `ODE.schrodingerOp V u x = E * u x` on all of `ℝ`. -/
theorem schrodingerOp_schrodingerIVP {V : ℝ → ℝ} (hV : Continuous V) (E x : ℝ) :
    ODE.schrodingerOp V (schrodingerIVP V E) x = E * schrodingerIVP V E x := by
  rw [ODE.schrodingerOp_apply, (hasDerivAt_deriv_schrodingerIVP hV E x).deriv]; ring

/-- Global uniqueness: any `C²` solution `u` of `ODE.schrodingerOp V u x = E * u x` with
`u 0 = 0` is `deriv u 0 * schrodingerIVP V E x`. -/
theorem eq_mul_schrodingerIVP_of_zero {V u : ℝ → ℝ} {E : ℝ}
    (hV : Continuous V) (hu : ContDiff ℝ 2 u) (hu0 : u 0 = 0)
    (hsol : ∀ x, ODE.schrodingerOp V u x = E * u x) :
    ∀ x, u x = deriv u 0 * schrodingerIVP V E x := fun x ↦ by
  let w : ℝ → ℝ := fun t ↦ u t - deriv u 0 * schrodingerIVP V E t
  have hw_cd : ContDiff ℝ 2 w := hu.sub (contDiff_const.mul (contDiff_schrodingerIVP hV E))
  have hw_sol : ∀ t, ODE.schrodingerOp V w t = E * w t := fun t ↦ by
    have hw : w = fun s ↦ u s + (-deriv u 0) * schrodingerIVP V E s := funext fun _ ↦ by ring
    rw [hw, ODE.schrodingerOp_add hu.contDiffAt (contDiffAt_const.mul
      (contDiff_schrodingerIVP hV E).contDiffAt), ODE.schrodingerOp_smul, hsol t,
      schrodingerOp_schrodingerIVP hV E t]; ring
  have hw'0 : deriv w 0 = 0 := by
    have h := ((hasDerivAt_of_two' hu 0).sub
      ((hasDerivAt_schrodingerIVP hV E 0).const_mul (deriv u 0))).deriv
    change deriv w 0 = deriv u 0 - deriv u 0 * deriv (schrodingerIVP V E) 0 at h
    rw [h, deriv_schrodingerIVP_zero hV E, mul_one, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_schrodingerOp_eq' hV hw_cd hw_sol (by simp [w, hu0]) hw'0 x)

/-- Odd reflection symmetry of `schrodingerIVP V E` when `V` is even. -/
theorem schrodingerIVP_neg_of_even {V : ℝ → ℝ} (hV : Continuous V)
    (hV_even : ∀ x, V (-x) = V x) (E x : ℝ) :
    schrodingerIVP V E (-x) = -schrodingerIVP V E x := by
  let u : ℝ → ℝ := fun t ↦ -schrodingerIVP V E (-t)
  have hu_cd : ContDiff ℝ 2 u := ((contDiff_schrodingerIVP hV E).comp contDiff_neg).neg
  have hu_d1 : ∀ t, deriv u t = deriv (schrodingerIVP V E) (-t) := fun t ↦ by
    rw [show u = -fun s ↦ schrodingerIVP V E (-s) from rfl]
    simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using
      (((hasDerivAt_schrodingerIVP hV E (-t)).comp t (hasDerivAt_neg t)).neg).deriv
  have hu_d2 : ∀ t, deriv (deriv u) t = -((V (-t) - E) * schrodingerIVP V E (-t)) := fun t ↦ by
    rw [show deriv u = fun s ↦ deriv (schrodingerIVP V E) (-s) from funext hu_d1]
    simpa only [Function.comp_def, mul_neg, mul_one] using
      ((hasDerivAt_deriv_schrodingerIVP hV E (-t)).comp t (hasDerivAt_neg t)).deriv
  have hu_sol : ∀ t, ODE.schrodingerOp V u t = E * u t := fun t ↦ by
    rw [ODE.schrodingerOp_apply, hu_d2 t]; dsimp only [u]; rw [← hV_even t]; ring
  have huniq := eq_mul_schrodingerIVP_of_zero hV hu_cd (by simp [u]) hu_sol x
  rw [hu_d1 0, neg_zero, deriv_schrodingerIVP_zero hV E, one_mul] at huniq
  linarith [show u x = -schrodingerIVP V E (-x) from rfl]

/-- Uniform continuous dependence of `(schrodingerIVP V E, deriv (schrodingerIVP V E))` on `E`
over compact intervals `[0, T]`. -/
theorem exists_delta_schrodingerIVP_sub_lt {V : ℝ → ℝ} (hV : Continuous V) (E₀ T ε : ℝ)
    (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ > 0, ∀ E, |E - E₀| < δ → ∀ x ∈ Icc 0 T,
      |schrodingerIVP V E x - schrodingerIVP V E₀ x| < ε ∧
        |deriv (schrodingerIVP V E) x - deriv (schrodingerIVP V E₀) x| < ε := by
  let u₀ := schrodingerIVP V E₀
  obtain ⟨M₀r, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_schrodingerIVP hV E₀).continuous.continuousOn (s := Icc 0 T)
  obtain ⟨MVr, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hV.sub (continuous_const : Continuous fun _ : ℝ ↦ E₀)).continuousOn (s := Icc 0 T)
  let M₀ := max 0 M₀r; let MV := max 0 MVr; let K := max 1 (MV + 1)
  have hK_pos : 0 < K := by positivity
  have hexp1 : 0 ≤ Real.exp (K * T) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK_pos.le hT))
  let B := M₀ / K * (Real.exp (K * T) - 1) + 1; have hB_pos : 0 < B := by positivity
  refine ⟨min 1 (ε / B), lt_min one_pos (div_pos hε hB_pos), fun E hE x hx ↦ ?_⟩
  let F : ℝ → ℝ × ℝ := fun t ↦
    (schrodingerIVP V E t - u₀ t, deriv (schrodingerIVP V E) t - deriv u₀ t)
  let F' : ℝ → ℝ × ℝ := fun t ↦
    (deriv (schrodingerIVP V E) t - deriv u₀ t,
      (V t - E) * (schrodingerIVP V E t - u₀ t) + (E₀ - E) * u₀ t)
  have hF_deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (F' t) (Ici t) t := fun t _ ↦ by
    have h2 : HasDerivAt (fun s ↦ deriv (schrodingerIVP V E) s - deriv u₀ s) (F' t).2 t :=
      ((hasDerivAt_deriv_schrodingerIVP hV E t).fun_sub
        (hasDerivAt_deriv_schrodingerIVP hV E₀ t)).congr_deriv (by dsimp [F', u₀]; ring)
    exact (((hasDerivAt_schrodingerIVP hV E t).fun_sub
      (hasDerivAt_schrodingerIVP hV E₀ t)).hasDerivWithinAt).prodMk h2.hasDerivWithinAt
  have hF_bound : ∀ t ∈ Ico 0 T, ‖F' t‖ ≤ K * ‖F t‖ + |E - E₀| * M₀ := fun t ht ↦ by
    have htI : t ∈ Icc 0 T := Ico_subset_Icc_self ht
    rw [Prod.norm_def, max_le_iff]; refine ⟨?_, ?_⟩
    · calc ‖(F' t).1‖ = ‖(F t).2‖ := rfl
        _ ≤ ‖F t‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        _ ≤ K * ‖F t‖ := le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)
        _ ≤ K * ‖F t‖ + |E - E₀| * M₀ :=
            le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) (le_max_left _ _))
    · have h1 : |V t - E₀| ≤ MV := (Real.norm_eq_abs _ ▸ hMV t htI).trans (le_max_right _ _)
      have h2 : |E₀ - E| ≤ 1 := abs_sub_comm E₀ E ▸ (lt_of_lt_of_le hE (min_le_left _ _)).le
      have hVE : |V t - E| ≤ K := (show V t - E = (V t - E₀) + (E₀ - E) by ring) ▸
        (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_max_right _ _))
      have hu₀_bd : |u₀ t| ≤ M₀ := (Real.norm_eq_abs _ ▸ hM₀ t htI).trans (le_max_right _ _)
      have hF1_bd : |schrodingerIVP V E t - u₀ t| ≤ ‖F t‖ :=
        Real.norm_eq_abs _ ▸ (le_max_left _ _).trans_eq (Prod.norm_def (F t)).symm
      rw [Real.norm_eq_abs]; dsimp only [F']
      calc |(V t - E) * (schrodingerIVP V E t - u₀ t) + (E₀ - E) * u₀ t|
          ≤ |V t - E| * |schrodingerIVP V E t - u₀ t| + |E₀ - E| * |u₀ t| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ K * ‖F t‖ + |E - E₀| * M₀ := by rw [abs_sub_comm E₀ E]; gcongr
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (((contDiff_schrodingerIVP hV E).continuous.sub
      (contDiff_schrodingerIVP hV E₀).continuous).prodMk
      ((continuous_deriv_of_two' (contDiff_schrodingerIVP hV E)).sub
        (continuous_deriv_of_two' (contDiff_schrodingerIVP hV E₀)))).continuousOn
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le hF_cont hF_deriv
    (by rw [show ‖F 0‖ = 0 by simp [F, u₀, deriv_schrodingerIVP_zero hV]]) hF_bound x hx
  rw [sub_zero, gronwallBound_of_K_ne_0 hK_pos.ne'] at hgr
  have hbound_lt : ‖F x‖ < ε := by
    have hexp : Real.exp (K * x) - 1 ≤ Real.exp (K * T) - 1 :=
      sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hK_pos.le)) 1
    have h1 : ‖F x‖ ≤ |E - E₀| * (M₀ / K * (Real.exp (K * T) - 1)) := hgr.trans (by
      calc 0 * Real.exp (K * x) + |E - E₀| * M₀ / K * (Real.exp (K * x) - 1)
          = |E - E₀| * (M₀ / K * (Real.exp (K * x) - 1)) := by ring
        _ ≤ |E - E₀| * (M₀ / K * (Real.exp (K * T) - 1)) := by gcongr)
    exact h1.trans_lt
      ((mul_le_mul_of_nonneg_left (by dsimp [B]; linarith) (abs_nonneg _)).trans_lt
        ((lt_div_iff₀ hB_pos).mp (lt_of_lt_of_le hE (min_le_right _ _))))
  rw [Prod.norm_def, max_lt_iff] at hbound_lt; simpa only [Real.norm_eq_abs] using hbound_lt

/-! ### 2. Multi-Mode Shooting in Deep Symmetric Potential Wells -/

private def HasAtLeastPosZeros (V : ℝ → ℝ) (E : ℝ) (m : ℕ) : Prop :=
  ∃ z : Fin m → ℝ, StrictMono z ∧ (∀ i, 0 < z i) ∧ ∀ i, schrodingerIVP V E (z i) = 0

private lemma deriv_schrodingerIVP_ne_of_zero {V : ℝ → ℝ} {E w : ℝ} (hV : Continuous V)
    (hw : schrodingerIVP V E w = 0) : deriv (schrodingerIVP V E) w ≠ 0 := fun hd ↦ by
  have hz := eq_zero_of_schrodingerOp_eq' hV (contDiff_schrodingerIVP hV E)
    (schrodingerOp_schrodingerIVP hV E) hw hd
  have hd0 : deriv (schrodingerIVP V E) 0 = 0 := by
    rw [show schrodingerIVP V E = fun _ ↦ 0 from funext hz, deriv_const']
  linarith [deriv_schrodingerIVP_zero hV E]

private lemma tendsto_schrodingerIVP_of_tendsto {V : ℝ → ℝ} {E₀ x : ℝ} {Eseq : ℕ → ℝ}
    (hV : Continuous V) (hx : 0 ≤ x) (hE : Tendsto Eseq atTop (𝓝 E₀)) :
    Tendsto (fun n ↦ schrodingerIVP V (Eseq n) x) atTop (𝓝 (schrodingerIVP V E₀ x)) ∧
      Tendsto (fun n ↦ deriv (schrodingerIVP V (Eseq n)) x) atTop
        (𝓝 (deriv (schrodingerIVP V E₀) x)) := by
  rw [Metric.tendsto_atTop, Metric.tendsto_atTop]
  exact ⟨fun ε hε ↦ let ⟨δ, hδ, hd⟩ := exists_delta_schrodingerIVP_sub_lt hV E₀ x ε hx hε
      let ⟨N, hN⟩ := Metric.tendsto_atTop.mp hE δ hδ
      ⟨N, fun n hn ↦ (hd _ (by simpa [Real.dist_eq] using hN n hn) x ⟨hx, le_rfl⟩).1⟩,
    fun ε hε ↦ let ⟨δ, hδ, hd⟩ := exists_delta_schrodingerIVP_sub_lt hV E₀ x ε hx hε
      let ⟨N, hN⟩ := Metric.tendsto_atTop.mp hE δ hδ
      ⟨N, fun n hn ↦ (hd _ (by simpa [Real.dist_eq] using hN n hn) x ⟨hx, le_rfl⟩).2⟩⟩

private lemma monotoneOn_mul_deriv_of_sub_pos {V : ℝ → ℝ} {E X₀ : ℝ} (hV : Continuous V)
    (hsub : ∀ x ≥ X₀, E ≤ V x) :
    MonotoneOn (fun t ↦ schrodingerIVP V E t * deriv (schrodingerIVP V E) t) (Ici X₀) := by
  let u := schrodingerIVP V E; have hu_cd := contDiff_schrodingerIVP hV E
  refine monotoneOn_of_deriv_nonneg (convex_Ici X₀)
    (hu_cd.continuous.mul (continuous_deriv_of_two' hu_cd)).continuousOn
    (fun t _ ↦ ((hasDerivAt_schrodingerIVP hV E t).mul
      (hasDerivAt_deriv_of_two' hu_cd t)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ ?_
  have hd : HasDerivAt (fun s ↦ u s * deriv u s) (deriv u t ^ 2 + (V t - E) * u t ^ 2) t :=
    ((hasDerivAt_schrodingerIVP hV E t).mul (hasDerivAt_deriv_of_two' hu_cd t)).congr_deriv
      (by dsimp [u]; rw [(hasDerivAt_deriv_schrodingerIVP hV E t).deriv]; ring)
  rw [hd.deriv]; exact add_nonneg (sq_nonneg _)
    (mul_nonneg (sub_nonneg.mpr (hsub t (interior_subset ht))) (sq_nonneg _))

private lemma at_most_one_zero_of_sub_pos {V : ℝ → ℝ} {E X₀ a b : ℝ}
    (hV : Continuous V) (hsub : ∀ x ≥ X₀, E < V x) (ha : X₀ ≤ a) (hab : a < b)
    (hua : schrodingerIVP V E a = 0) (hub : schrodingerIVP V E b = 0) : False := by
  let u := schrodingerIVP V E; let f : ℝ → ℝ := fun t ↦ u t * deriv u t
  have hf_mono : MonotoneOn f (Icc a b) :=
    (monotoneOn_mul_deriv_of_sub_pos hV fun x hx ↦ (hsub x hx).le).mono fun _ ht ↦ ha.trans ht.1
  have hf0 : ∀ t ∈ Icc a b, f t = 0 := fun t ht ↦ le_antisymm
    ((by dsimp [f, u]; rw [hub, zero_mul] : f b = 0) ▸ hf_mono ht (right_mem_Icc.mpr hab.le) ht.2)
    ((by dsimp [f, u]; rw [hua, zero_mul] : f a = 0) ▸ hf_mono (left_mem_Icc.mpr hab.le) ht ht.1)
  have hu2 : ∀ t ∈ Icc a b, u t * u t = 0 := fun t ht ↦ by
    have hd : ∀ x ∈ Icc a b, HasDerivWithinAt (fun s ↦ u s * u s) 0 (Icc a b) x := fun x hx ↦
      ((hasDerivAt_schrodingerIVP hV E x).mul
        (hasDerivAt_schrodingerIVP hV E x)).hasDerivWithinAt.congr_deriv
        (by have hfx := hf0 x hx; dsimp only [f, u, Pi.mul_apply] at hfx ⊢; linarith)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
      (fun _ _ ↦ by simp) (convex_Icc a b) (left_mem_Icc.mpr hab.le) ht
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt; simpa [u, hua] using hmvt
  have hu'm : deriv u ((a + b) / 2) = 0 := by
    have hev : u =ᶠ[𝓝 ((a + b) / 2)] 0 := Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) fun t ht ↦
      mul_self_eq_zero.mp (hu2 t (Ioo_subset_Icc_self ht))
    rw [hev.deriv_eq, Pi.zero_def, deriv_const']
  exact deriv_schrodingerIVP_ne_of_zero hV
    (mul_self_eq_zero.mp (hu2 _ ⟨by linarith, by linarith⟩)) hu'm

private lemma hasAtLeastPosZeros_of_well {V : ℝ → ℝ} {V₀ E L R : ℝ} {N : ℕ}
    (hV : Continuous V) (hL : 0 ≤ L) (hVE : V₀ < E)
    (hR : (N : ℝ) * (Real.pi / Real.sqrt (E - V₀)) ≤ R)
    (hwell : ∀ x ∈ Icc L (L + R), V x ≤ V₀) : HasAtLeastPosZeros V E N := by
  let omega := Real.sqrt (E - V₀); have hω : 0 < omega := Real.sqrt_pos.mpr (sub_pos.mpr hVE)
  have hex : ∀ j : Fin N, ∃ t ∈ Ioc (L + (j.val : ℝ) * (Real.pi / omega))
      (L + ((j.val + 1 : ℕ) : ℝ) * (Real.pi / omega)), schrodingerIVP V E t = 0 := fun j ↦ by
    let a := L + (j.val : ℝ) * (Real.pi / omega)
    let b := L + ((j.val + 1 : ℕ) : ℝ) * (Real.pi / omega)
    have hab : a < b := by
      dsimp [a, b]; push_cast; nlinarith [Real.pi_pos, div_pos Real.pi_pos hω]
    have haL : L ≤ a := by dsimp [a]; nlinarith [div_pos Real.pi_pos hω]
    have hbR : b ≤ L + R := add_le_add le_rfl ((mul_le_mul_of_nonneg_right
      (by exact_mod_cast j.isLt) (div_pos Real.pi_pos hω).le).trans hR)
    let w : ℝ → ℝ := fun t ↦ Real.sin (omega * (t - a))
    let w' : ℝ → ℝ := fun t ↦ omega * Real.cos (omega * (t - a))
    have hw1 : ∀ t, HasDerivAt w (w' t) t := fun t ↦
      (((hasDerivAt_id' t).sub_const a).const_mul omega).sin.congr_deriv (by dsimp [w']; ring)
    have hw2 : ∀ t, HasDerivAt w' (-((E - V₀) * w t)) t := fun t ↦
      (((((hasDerivAt_id' t).sub_const a).const_mul omega).cos).const_mul omega).congr_deriv (by
        have hω2 := Real.sq_sqrt (sub_pos.mpr hVE).le
        dsimp [w]; linear_combination -Real.sin (omega * (t - a)) * hω2)
    have hw_sl : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ E - V₀) w w' (Icc a b) := by
      rw [ODE.isSturmLiouvilleSolOn_iff]; intro t _
      exact ⟨zero_lt_one, by simpa using (hw1 t).hasDerivWithinAt, (hw2 t).hasDerivWithinAt⟩
    have hba : omega * (b - a) = Real.pi := by dsimp [a, b]; push_cast; field_simp [hω.ne']; ring
    have hwm : w ((a + b) / 2) ≠ 0 := by
      rw [show w ((a + b) / 2) = Real.sin (Real.pi / 2) by
        dsimp [w]; congr 1; linarith [hba]]
      simp
    rcases ODE.sturm_picone_comparison hab continuousOn_const continuousOn_const
        continuousOn_const (continuous_const.sub hV).continuousOn (fun _ _ ↦ le_rfl)
        (fun t ht ↦ sub_le_sub_left (hwell t ⟨haL.trans ht.1, ht.2.trans hbR⟩) E)
        hw_sl (isSturmLiouvilleSolOn_of_schrodingerOp' (contDiff_schrodingerIVP hV E)
          fun t _ ↦ schrodingerOp_schrodingerIVP hV E t) (by simp [w]) (by simp [w, hba])
        ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, hwm⟩ with ⟨t, ht, hut⟩ | ⟨_, hub, _⟩
    · exact ⟨t, ⟨ht.1, ht.2.le⟩, hut⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, hub⟩
  refine ⟨fun j ↦ (hex j).choose, fun i j hij ↦ ?_, fun i ↦ ?_, fun i ↦ (hex i).choose_spec.2⟩
  · have hle : ((i.val + 1 : ℕ) : ℝ) ≤ j.val := by exact_mod_cast hij
    calc (hex i).choose ≤ L + ((i.val + 1 : ℕ) : ℝ) * (Real.pi / omega) :=
          (hex i).choose_spec.1.2
      _ ≤ L + (j.val : ℝ) * (Real.pi / omega) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hle (div_pos Real.pi_pos hω).le)
      _ < (hex j).choose := (hex j).choose_spec.1.1
  · linarith [(hex i).choose_spec.1.1,
      mul_nonneg (Nat.cast_nonneg i.val) (div_pos Real.pi_pos hω).le]

private lemma limit_pos_zeros_of_seq {V : ℝ → ℝ} {E₀ B : ℝ} {m : ℕ}
    (hV : Continuous V) (hB : 0 ≤ B) {Eseq : ℕ → ℝ} (hE_lim : Tendsto Eseq atTop (𝓝 E₀))
    {zseq : ℕ → Fin m → ℝ} (hz_mono : ∀ n, StrictMono (zseq n))
    (hz_pos : ∀ n i, 0 < zseq n i) (hz_le : ∀ n i, zseq n i ≤ B)
    (hz_zero : ∀ n i, schrodingerIVP V (Eseq n) (zseq n i) = 0) :
    ∃ z : Fin m → ℝ, StrictMono z ∧ (∀ i, 0 < z i) ∧ (∀ i, z i ≤ B) ∧
      ∀ i, schrodingerIVP V E₀ (z i) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  obtain ⟨z, hz_mem, φ, hφ_mono, hz_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin m ↦ (isCompact_Icc : IsCompact (Icc (0 : ℝ) B))).tendsto_subseq
      (x := zseq) fun n i _ ↦ ⟨(hz_pos n i).le, hz_le n i⟩
  rw [tendsto_pi_nhds] at hz_lim
  have hunif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ Icc 0 B,
      |schrodingerIVP V (Eseq (φ k)) x - schrodingerIVP V E₀ x| < ε ∧
        |deriv (schrodingerIVP V (Eseq (φ k))) x - deriv (schrodingerIVP V E₀) x| < ε :=
    fun ε hε ↦ by
      obtain ⟨δ, hδ, hdel⟩ := exists_delta_schrodingerIVP_sub_lt hV E₀ B ε hB hε
      filter_upwards [(hE_lim.comp hφ_mono.tendsto_atTop) (Metric.ball_mem_nhds E₀ hδ)]
        with k hk x hx
      exact hdel _ (by simpa only [Set.mem_preimage, Function.comp_apply, Metric.mem_ball,
        Real.dist_eq] using hk) x hx
  have hlim_zero : ∀ {G : ℝ → ℝ → ℝ} {ξ : ℕ → ℝ} {w : ℝ},
      Continuous (G E₀) → (∀ k, ξ k ∈ Icc 0 B) → Tendsto ξ atTop (𝓝 w) →
      (∀ ε > 0, ∀ᶠ k in atTop, ∀ x ∈ Icc 0 B, |G (Eseq (φ k)) x - G E₀ x| < ε) →
      (∀ k, G (Eseq (φ k)) (ξ k) = 0) → G E₀ w = 0 := fun {G ξ w} hGc hξB hξl hGu hG0 ↦ by
    by_contra hne; let ε := |G E₀ w| / 2; have hε : 0 < ε := half_pos (abs_pos.mpr hne)
    obtain ⟨k, hk1, hk2⟩ := ((hGu ε hε).and (hξl (hGc.continuousAt
      (Metric.ball_mem_nhds _ hε)))).exists
    have h1 := hk1 (ξ k) (hξB k); rw [hG0 k, zero_sub, abs_neg] at h1
    have h2 : |G E₀ (ξ k) - G E₀ w| < ε := by
      simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hk2
    have htri := abs_sub_abs_le_abs_sub (G E₀ w) (G E₀ (ξ k))
    rw [abs_sub_comm (G E₀ w)] at htri; dsimp [ε] at h1 h2; linarith
  have hz_eq : ∀ i, schrodingerIVP V E₀ (z i) = 0 := fun i ↦
    hlim_zero (contDiff_schrodingerIVP hV E₀).continuous (fun k ↦ ⟨(hz_pos _ i).le, hz_le _ i⟩)
      (hz_lim i) (fun ε hε ↦ (hunif ε hε).mono fun _ hk x hx ↦ (hk x hx).1)
      (fun k ↦ hz_zero (φ k) i)
  have hrolle : ∀ (a b : ℕ → ℝ) (w : ℝ), schrodingerIVP V E₀ w = 0 →
      (∀ k, 0 ≤ a k) → (∀ k, a k < b k) → (∀ k, b k ≤ B) →
      (∀ k, schrodingerIVP V (Eseq (φ k)) (a k) = 0) →
      (∀ k, schrodingerIVP V (Eseq (φ k)) (b k) = 0) →
      Tendsto a atTop (𝓝 w) → Tendsto b atTop (𝓝 w) → False :=
    fun a b w hw0 ha0 hab hbB hua hub hal hbl ↦ by
      have hr : ∀ k, ∃ ξ ∈ Ioo (a k) (b k), deriv (schrodingerIVP V (Eseq (φ k))) ξ = 0 :=
        fun k ↦ exists_deriv_eq_zero (hab k)
          (contDiff_schrodingerIVP hV (Eseq (φ k))).continuous.continuousOn (by rw [hua k, hub k])
      exact deriv_schrodingerIVP_ne_of_zero hV hw0 (hlim_zero
        (G := fun E x ↦ deriv (schrodingerIVP V E) x)
        (continuous_deriv_of_two' (contDiff_schrodingerIVP hV E₀))
        (fun k ↦ ⟨(ha0 k).trans (hr k).choose_spec.1.1.le, (hr k).choose_spec.1.2.le.trans
          (hbB k)⟩)
        (tendsto_of_tendsto_of_tendsto_of_le_of_le hal hbl
          (fun k ↦ (hr k).choose_spec.1.1.le) (fun k ↦ (hr k).choose_spec.1.2.le))
        (fun ε hε ↦ (hunif ε hε).mono fun _ hk x hx ↦ (hk x hx).2) (fun k ↦ (hr k).choose_spec.2))
  have hz_le_m : ∀ i j : Fin m, i < j → z i ≤ z j := fun i j hij ↦
    le_of_tendsto_of_tendsto (hz_lim i) (hz_lim j)
      (Eventually.of_forall fun k ↦ (hz_mono (φ k) hij).le)
  have hz_pos0 : 0 < z ⟨0, hm_pos⟩ := lt_of_le_of_ne (hz_mem ⟨0, hm_pos⟩ (mem_univ _)).1 fun h0 ↦
    hrolle (fun _ ↦ 0) (fun k ↦ zseq (φ k) ⟨0, hm_pos⟩) 0 (schrodingerIVP_zero V E₀)
      (fun _ ↦ le_rfl) (fun k ↦ hz_pos (φ k) ⟨0, hm_pos⟩) (fun k ↦ hz_le (φ k) ⟨0, hm_pos⟩)
      (fun _ ↦ schrodingerIVP_zero V _) (fun k ↦ hz_zero (φ k) _)
      tendsto_const_nhds (h0 ▸ hz_lim ⟨0, hm_pos⟩)
  refine ⟨z, fun i j hij ↦ lt_of_le_of_ne (hz_le_m i j hij) (fun heq ↦
      hrolle (fun k ↦ zseq (φ k) i) (fun k ↦ zseq (φ k) j) (z i) (hz_eq i)
        (fun k ↦ (hz_pos _ i).le) (fun k ↦ hz_mono (φ k) hij) (fun k ↦ hz_le _ j)
        (fun k ↦ hz_zero _ i) (fun k ↦ hz_zero _ j) (hz_lim i) (heq ▸ hz_lim j)),
    fun i ↦ lt_of_lt_of_le hz_pos0 (by
      rcases eq_or_lt_of_le (Fin.mk_le_mk.mpr (Nat.zero_le i.val)) with h0i | hlt
      · exact le_of_eq (congrArg z (Fin.ext (congrArg Fin.val h0i)))
      · exact hz_le_m ⟨0, hm_pos⟩ i hlt),
    fun i ↦ (hz_mem i (mem_univ _)).2, hz_eq⟩

private lemma open_hasAtLeastPosZeros {V : ℝ → ℝ} {E₀ : ℝ} {m : ℕ}
    (hV : Continuous V) (hm : HasAtLeastPosZeros V E₀ m) :
    ∃ δ > 0, ∀ E, |E - E₀| < δ → HasAtLeastPosZeros V E m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact ⟨1, one_pos, fun _ _ ↦ ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩⟩
  obtain ⟨z, hz_mono, hz_pos, hz_zero⟩ := hm; have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let u₀ := schrodingerIVP V E₀; have hu₀_cd := contDiff_schrodingerIVP hV E₀
  have hdu₀ : ∀ i : Fin m, deriv u₀ (z i) ≠ 0 :=
    fun i ↦ deriv_schrodingerIVP_ne_of_zero hV (hz_zero i)
  have hopp : ∀ i : Fin m, ∀ᶠ r in 𝓝[>] 0, u₀ (z i - r) * u₀ (z i + r) < 0 := fun i ↦ by
    have hneg_lt : Tendsto (fun r : ℝ ↦ -r) (𝓝[>] 0) (𝓝[<] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨by simpa only [neg_zero] using
          (continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)),
        eventually_nhdsWithin_of_forall fun r hr ↦ neg_lt_zero.mpr (mem_Ioi.mp hr)⟩
    have hr : Tendsto (fun r ↦ u₀ (z i + r) / r) (𝓝[>] 0) (𝓝 (deriv u₀ (z i))) :=
      (hasDerivAt_of_two' hu₀_cd (z i)).tendsto_slope_zero_right.congr fun r ↦ by
        dsimp [u₀]; simp [inv_mul_eq_div, hz_zero i]
    have hl : Tendsto (fun r ↦ -(u₀ (z i - r) / r)) (𝓝[>] 0) (𝓝 (deriv u₀ (z i))) :=
      ((hasDerivAt_of_two' hu₀_cd (z i)).tendsto_slope_zero_left.comp hneg_lt).congr fun r ↦ by
        dsimp [u₀]; simp [inv_mul_eq_div, hz_zero i, sub_eq_add_neg]
    filter_upwards [(hr.mul hl) (Ioi_mem_nhds (mul_self_pos.mpr (hdu₀ i))),
      self_mem_nhdsWithin] with r hr_pos_lim hr_pos
    have hdiv : 0 < -(u₀ (z i - r) * u₀ (z i + r) / r ^ 2) := by
      simpa only [show (u₀ (z i + r) / r) * -(u₀ (z i - r) / r) =
        -(u₀ (z i - r) * u₀ (z i + r) / r ^ 2) by ring] using mem_Ioi.mp hr_pos_lim
    exact (div_neg_iff.mp (neg_pos.mp hdiv)).elim
      (fun h ↦ absurd h.2 (not_lt.mpr (sq_nonneg r))) (fun h ↦ h.1)
  have hall_ev : ∀ᶠ r in 𝓝[>] 0, (∀ i, u₀ (z i - r) * u₀ (z i + r) < 0) ∧
      (0 < z ⟨0, hm_pos⟩ - r) ∧ (∀ i j : Fin m, i < j → z i + r < z j - r) := by
    have h2 : ∀ᶠ r in 𝓝[>] 0, 0 < z ⟨0, hm_pos⟩ - r :=
      Eventually.mono (Ioo_mem_nhdsGT (hz_pos ⟨0, hm_pos⟩)) fun r hr ↦ by linarith [hr.2]
    have h3 : ∀ᶠ r in 𝓝[>] 0, ∀ i j : Fin m, r < (if i < j then (z j - z i) / 3 else 1) :=
      Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦
        Eventually.mono (Ioo_mem_nhdsGT (show (0 : ℝ) < if i < j then (z j - z i) / 3 else 1 by
          split_ifs with h <;> [linarith [hz_mono h]; exact one_pos])) fun _ hr ↦ hr.2
    filter_upwards [Filter.eventually_all.mpr hopp, h2, h3, self_mem_nhdsWithin]
      with r h1 h2 h3 hp
    refine ⟨h1, h2, fun i j hij ↦ ?_⟩
    have hlt := h3 i j; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h)] at hlt
    linarith [mem_Ioi.mp hp]
  obtain ⟨r, ⟨hr1, hr2, hr3⟩, hr_pos⟩ := (hall_ev.and self_mem_nhdsWithin).exists
  let εi : Fin m → ℝ := fun i ↦ min |u₀ (z i - r)| |u₀ (z i + r)|
  let ε := Finset.univ.inf' Finset.univ_nonempty εi
  have hε_pos : 0 < ε := (Finset.lt_inf'_iff _).mpr fun i _ ↦
    lt_min (abs_pos.mpr (left_ne_zero_of_mul (hr1 i).ne))
      (abs_pos.mpr (right_ne_zero_of_mul (hr1 i).ne))
  let T := z ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ + r
  have hT_nn : 0 ≤ T := by
    have hle : z ⟨0, hm_pos⟩ ≤ z ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ :=
      hz_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    linarith [hz_pos ⟨0, hm_pos⟩, mem_Ioi.mp hr_pos]
  obtain ⟨δ, hδ_pos, hdel⟩ := exists_delta_schrodingerIVP_sub_lt hV E₀ T ε hT_nn hε_pos
  refine ⟨δ, hδ_pos, fun E hE ↦ ?_⟩
  have hex : ∀ i : Fin m, ∃ w ∈ Icc (z i - r) (z i + r), schrodingerIVP V E w = 0 := fun i ↦ by
    have hle_z : z i ≤ z ⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ :=
      hz_mono.monotone (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt))
    have h0_le : z ⟨0, hm_pos⟩ ≤ z i := hz_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
    have ha_lt := (hdel E hE (z i - r) ⟨by linarith [hr2, h0_le],
      by dsimp [T]; linarith [hle_z, mem_Ioi.mp hr_pos]⟩).1.trans_le
      ((Finset.inf'_le εi (Finset.mem_univ i)).trans (min_le_left _ _))
    have hb_lt := (hdel E hE (z i + r) ⟨by linarith [hz_pos i, mem_Ioi.mp hr_pos],
      by dsimp [T]; linarith [hle_z]⟩).1.trans_le
      ((Finset.inf'_le εi (Finset.mem_univ i)).trans (min_le_right _ _))
    have hab : z i - r ≤ z i + r := by linarith [mem_Ioi.mp hr_pos]
    rcases mul_neg_iff.mp (hr1 i) with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
    · rw [abs_of_pos ha_pos] at ha_lt; rw [abs_of_neg hb_neg] at hb_lt
      exact intermediate_value_Icc' hab (contDiff_schrodingerIVP hV E).continuous.continuousOn
        ⟨by linarith [(abs_lt.mp hb_lt).2], by linarith [(abs_lt.mp ha_lt).1]⟩
    · rw [abs_of_neg ha_neg] at ha_lt; rw [abs_of_pos hb_pos] at hb_lt
      exact intermediate_value_Icc hab (contDiff_schrodingerIVP hV E).continuous.continuousOn
        ⟨by linarith [(abs_lt.mp ha_lt).2], by linarith [(abs_lt.mp hb_lt).1]⟩
  refine ⟨fun i ↦ (hex i).choose, fun i j hij ↦
    lt_of_le_of_lt (hex i).choose_spec.1.2 (lt_of_lt_of_le (hr3 i j hij) (hex j).choose_spec.1.1),
    fun i ↦ ?_, fun i ↦ (hex i).choose_spec.2⟩
  have h0_le : z ⟨0, hm_pos⟩ ≤ z i := hz_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  linarith [hr2, h0_le, (hex i).choose_spec.1.1]

private lemma memLp_of_sub_pos_of_nonpos_prod {V : ℝ → ℝ} {E X₀ δ : ℝ}
    (hV : Continuous V) (hV_even : ∀ x, V (-x) = V x)
    (hδ : 0 < δ) (hsub : ∀ x ≥ X₀, δ ≤ V x - E)
    (hprod : ∀ x ≥ X₀, schrodingerIVP V E x * deriv (schrodingerIVP V E) x ≤ 0) :
    MemLp (schrodingerIVP V E) 2 volume := by
  let u := schrodingerIVP V E; have hu_cd := contDiff_schrodingerIVP hV E
  let f : ℝ → ℝ := fun x ↦ u x * deriv u x
  have hf_d : ∀ x, HasDerivAt f (deriv u x ^ 2 + (V x - E) * u x ^ 2) x := fun x ↦
    ((hasDerivAt_schrodingerIVP hV E x).mul (hasDerivAt_deriv_of_two' hu_cd x)).congr_deriv
      (by rw [(hasDerivAt_deriv_of_two' hu_cd x).deriv,
        (hasDerivAt_deriv_schrodingerIVP hV E x).deriv]; ring)
  have hsq_int : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ u x ^ 2) volume a b :=
    fun a b ↦ (hu_cd.continuous.pow 2).intervalIntegrable a b
  let C := 2 * (∫ x in 0..X₀, u x ^ 2) + 2 * (-f X₀ / δ)
  rw [memLp_two_iff_integrable_sq hu_cd.continuous.aestronglyMeasurable]
  refine integrable_of_intervalIntegral_norm_bounded C
    (fun R ↦ (hu_cd.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot tendsto_id ?_
  filter_upwards [eventually_ge_atTop X₀] with R hR
  have htail : δ * ∫ x in X₀..R, u x ^ 2 ≤ -f X₀ := by
    rw [← intervalIntegral.integral_const_mul]
    have hc_int : IntervalIntegrable (fun x ↦ deriv u x ^ 2 + (V x - E) * u x ^ 2) volume X₀ R :=
      (((continuous_deriv_of_two' hu_cd).pow 2).add
        ((hV.sub continuous_const).mul (hu_cd.continuous.pow 2))).intervalIntegrable X₀ R
    have hle := intervalIntegral.integral_mono_on hR ((hsq_int X₀ R).const_mul δ) hc_int
      fun x hx ↦ by nlinarith [hsub x hx.1, sq_nonneg (u x), sq_nonneg (deriv u x)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hf_d x) hc_int
    linarith [hprod R hR]
  have hdiv : ∫ x in X₀..R, u x ^ 2 ≤ -f X₀ / δ := (le_div_iff₀' hδ).mpr htail
  have hneg : ∫ x in (-R)..0, u x ^ 2 = ∫ x in 0..R, u x ^ 2 := by
    have h := (intervalIntegral.integral_comp_neg (a := 0) (b := R) (f := fun x ↦ u x ^ 2)).symm
    simpa only [neg_zero, u, schrodingerIVP_neg_of_even hV hV_even, neg_sq] using h
  have hnorm : ∫ x in (-R)..R, ‖u x ^ 2‖ = 2 * ∫ x in 0..R, u x ^ 2 := by
    rw [intervalIntegral.integral_congr
        (fun x _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]),
      ← intervalIntegral.integral_add_adjacent_intervals (hsq_int (-R) 0) (hsq_int 0 R),
      hneg, two_mul]
  change ∫ x in (-R)..R, ‖u x ^ 2‖ ≤ C
  rw [hnorm, ← intervalIntegral.integral_add_adjacent_intervals (hsq_int 0 X₀) (hsq_int X₀ R)]
  dsimp only [C]; linarith

/-- **Multi-mode shooting in a deep symmetric well**: under a continuous bounded even potential
`V` approaching `Λ > 0` at `+∞` with odd zero mode `η₀` (`H η₀ = 0`, no positive zeros) and a
well `V ≤ V₀ < Λ` on `[L, L + R]` (`0 ≤ L`) of width `R > N * π / √(Λ - V₀)`, there exist `N`
strictly increasing eigenvalues `0 = E 0 < E 1 < ... < E (N - 1) < Λ` with odd `L²` eigenmodes. -/
theorem exists_distinct_odd_eigenmodes_of_well {V η₀ : ℝ → ℝ} {Λ V₀ L R : ℝ} (N : ℕ)
    (hV_cont : Continuous V) (hV_bdd : ∃ M, ∀ x, |V x| ≤ M) (hV_even : ∀ x, V (-x) = V x)
    (hV_lim : Tendsto V atTop (𝓝 Λ)) (hΛ : 0 < Λ)
    (hη₀_cd : ContDiff ℝ 2 η₀) (hη₀_zero : η₀ 0 = 0)
    (hη₀_ne : ∀ x > 0, η₀ x ≠ 0) (hη₀_L2 : MemLp η₀ 2 volume)
    (hη₀_sol : ∀ x, ODE.schrodingerOp V η₀ x = 0)
    (hV₀ : V₀ < Λ) (hL : 0 ≤ L) (hR : (N : ℝ) * Real.pi / Real.sqrt (Λ - V₀) < R)
    (hwell : ∀ x ∈ Set.Icc L (L + R), V x ≤ V₀) :
    ∃ (E : Fin N → ℝ) (ψ : Fin N → ℝ → ℝ),
      StrictMono E ∧ (∀ h0 : 0 < N, E ⟨0, h0⟩ = 0) ∧ (∀ k, E k < Λ) ∧
        ∀ k, IsSchrodingerEigenmode V (ψ k) (E k) ∧ (∀ x, ψ k (-x) = -ψ k x) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun h0 ↦ absurd h0 (Nat.lt_irrefl 0),
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  have hη₀_eig : IsSchrodingerEigenmode V η₀ 0 :=
    ⟨hη₀_cd, hη₀_L2, ⟨1, hη₀_ne 1 zero_lt_one⟩, fun x ↦ (hη₀_sol x).trans (zero_mul _).symm⟩
  have hη₀_odd : ∀ x, η₀ (-x) = -η₀ x := by
    rcases even_or_odd_of_isSchrodingerEigenmode hV_cont hV_bdd hV_even hη₀_eig with
      ⟨_, hne⟩ | ⟨hodd, _⟩
    · exact absurd hη₀_zero hne
    · exact hodd
  have hu0_ne : ∀ x > 0, schrodingerIVP V 0 x ≠ 0 := fun x hx hux ↦ by
    have heq := eq_mul_schrodingerIVP_of_zero hV_cont hη₀_cd hη₀_zero
      (fun t ↦ (hη₀_sol t).trans (zero_mul _).symm) x
    rw [hux, mul_zero] at heq; exact hη₀_ne x hx heq
  obtain ⟨E_star, hE_star_mem, hE_star_R⟩ : ∃ E : ℝ, E ∈ Ioo (max 0 V₀) Λ ∧
      (N : ℝ) * (Real.pi / Real.sqrt (E - V₀)) < R := by
    have hcont : ContinuousAt (fun E ↦ (N : ℝ) * (Real.pi / Real.sqrt (E - V₀))) Λ :=
      ContinuousAt.mul continuousAt_const (ContinuousAt.div continuousAt_const
        ((continuousAt_id.sub continuousAt_const).sqrt) (Real.sqrt_pos.mpr (sub_pos.mpr hV₀)).ne')
    exact Filter.Eventually.exists (Filter.inter_mem (Ioo_mem_nhdsLT (max_lt hΛ hV₀))
      ((hcont.tendsto.mono_left nhdsWithin_le_nhds) (Iio_mem_nhds
        (by simpa only [mul_div_assoc] using hR))))
  have hE_star_pos : 0 < E_star := (le_max_left 0 V₀).trans_lt hE_star_mem.1
  have hE_star_N := hasAtLeastPosZeros_of_well hV_cont hL
    ((le_max_right 0 V₀).trans_lt hE_star_mem.1) hE_star_R.le hwell
  let δ := (Λ - E_star) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hE_star_mem.2)
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hV_lim (Ioi_mem_nhds
    (by dsimp only [δ]; linarith [hE_star_mem.2] : E_star + δ < Λ)))
  let X₀ := max 1 X₁; have hX₀_ge1 : 1 ≤ X₀ := le_max_left 1 X₁
  have htail_bd : ∀ x ≥ X₀, ∀ E ≤ E_star, δ ≤ V x - E := fun x hx E hE ↦ by
    have hx₁ : E_star + δ < V x := hX₁ x ((le_max_right 1 X₁).trans hx); linarith
  let S : ℕ → Set ℝ := fun k ↦ {E ∈ Ioc 0 E_star | HasAtLeastPosZeros V E (k + 1)}
  let E_shot : ℕ → ℝ := fun k ↦ sInf (S k)
  have hE_star_S : ∀ {k}, k < N → E_star ∈ S k := fun {k} hk ↦ by
    obtain ⟨z, hz1, hz2, hz3⟩ := hE_star_N
    exact ⟨⟨hE_star_pos, le_rfl⟩, fun i ↦ z (Fin.castLE (by omega) i),
      fun _ _ hij ↦ hz1 hij, fun _ ↦ hz2 _, fun _ ↦ hz3 _⟩
  have hS_props : ∀ k, 1 ≤ k → k < N →
      (0 < E_shot k ∧ E_shot k ≤ E_star) ∧ HasAtLeastPosZeros V (E_shot k) k ∧
        ¬ HasAtLeastPosZeros V (E_shot k) (k + 1) ∧
        (∀ x ≥ X₀,
          schrodingerIVP V (E_shot k) x * deriv (schrodingerIVP V (E_shot k)) x ≤ 0) := by
    intro k hk1 hkN
    have hS_ne : (S k).Nonempty := ⟨E_star, hE_star_S hkN⟩
    have hS_bdd : BddBelow (S k) := ⟨0, fun _ h ↦ h.1.1.le⟩
    have hE_ge0 : 0 ≤ E_shot k := le_csInf hS_ne fun _ h ↦ h.1.1.le
    have hE_le : E_shot k ≤ E_star := csInf_le hS_bdd (hE_star_S hkN)
    have hex_seq : ∀ n : ℕ, ∃ E ∈ S k, E < E_shot k + 1 / (n + 1 : ℝ) := fun n ↦ by
      by_contra hall; push Not at hall
      linarith [le_csInf hS_ne hall, show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
    let Eseq : ℕ → ℝ := fun n ↦ (hex_seq n).choose
    have hEseq_mem : ∀ n, Eseq n ∈ S k := fun n ↦ (hex_seq n).choose_spec.1
    have hEseq_lim : Tendsto Eseq atTop (𝓝 (E_shot k)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := E_shot k)).add tendsto_one_div_add_atTop_nhds_zero_nat)
        (fun n ↦ csInf_le hS_bdd (hEseq_mem n)) (fun n ↦ (hex_seq n).choose_spec.2.le)
    let zseq : ℕ → Fin (k + 1) → ℝ := fun n ↦ (hEseq_mem n).2.choose
    have hzseq_prop : ∀ n, StrictMono (zseq n) ∧ (∀ i, 0 < zseq n i) ∧
        ∀ i, schrodingerIVP V (Eseq n) (zseq n i) = 0 := fun n ↦ (hEseq_mem n).2.choose_spec
    have hz_lt_X₀ : ∀ n (i : Fin k), zseq n i.castSucc ≤ X₀ := fun n i ↦ by
      by_contra hlt; push Not at hlt
      exact at_most_one_zero_of_sub_pos hV_cont
        (fun x hx ↦ by have := htail_bd x hx (Eseq n) (hEseq_mem n).1.2; linarith)
        hlt.le ((hzseq_prop n).1 (Fin.castSucc_lt_last i))
        ((hzseq_prop n).2.2 i.castSucc) ((hzseq_prop n).2.2 (Fin.last k))
    obtain ⟨zk, hzk_mono, hzk_pos, _, hzk_zero⟩ := limit_pos_zeros_of_seq hV_cont
      (by linarith) hEseq_lim (zseq := fun n (i : Fin k) ↦ zseq n i.castSucc)
      (fun n i j hij ↦ (hzseq_prop n).1 hij) (fun n i ↦ (hzseq_prop n).2.1 _) hz_lt_X₀
      (fun n i ↦ (hzseq_prop n).2.2 _)
    have hE_pos : 0 < E_shot k := lt_of_le_of_ne hE_ge0 (fun h0 ↦ by
      have hk_pos : 0 < k := by omega
      exact hu0_ne (zk ⟨0, hk_pos⟩) (hzk_pos ⟨0, hk_pos⟩) (h0 ▸ hzk_zero ⟨0, hk_pos⟩))
    have hnot_kp1 : ¬ HasAtLeastPosZeros V (E_shot k) (k + 1) := by
      intro hkp1; obtain ⟨δ', _, hopen⟩ := open_hasAtLeastPosZeros hV_cont hkp1
      let E' := max (E_shot k / 2) (E_shot k - δ' / 2)
      have hE'_lt : E' < E_shot k := max_lt (by linarith) (by linarith)
      have hE'_mem : E' ∈ S k :=
        ⟨⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hE'_lt.le.trans hE_le⟩,
          hopen E' (abs_lt.mpr ⟨by linarith [le_max_right (E_shot k / 2) (E_shot k - δ' / 2)],
            by linarith⟩)⟩
      linarith [csInf_le hS_bdd hE'_mem]
    have hprod : ∀ x ≥ X₀,
        schrodingerIVP V (E_shot k) x * deriv (schrodingerIVP V (E_shot k)) x ≤ 0 := by
      intro x₀ hx₀; by_contra hpos; push Not at hpos
      have htend := tendsto_schrodingerIVP_of_tendsto hV_cont (by linarith) hEseq_lim (x := x₀)
      have hev_gt : ∀ᶠ n in atTop, x₀ < zseq n (Fin.last k) := by
        by_contra hnot; rw [not_eventually] at hnot
        obtain ⟨φ, hφ_mono, hφ_le⟩ := extraction_of_frequently_atTop
          (P := fun n ↦ zseq n (Fin.last k) ≤ x₀) (hnot.mono fun _ h ↦ not_lt.mp h)
        obtain ⟨z, hz1, hz2, _, hz4⟩ := limit_pos_zeros_of_seq hV_cont (by linarith)
          (hEseq_lim.comp hφ_mono.tendsto_atTop) (fun m ↦ (hzseq_prop (φ m)).1)
          (fun m i ↦ (hzseq_prop (φ m)).2.1 i)
          (fun m i ↦ ((hzseq_prop (φ m)).1.monotone (Fin.le_last i)).trans (hφ_le m))
          (fun m i ↦ (hzseq_prop (φ m)).2.2 i)
        exact hnot_kp1 ⟨z, hz1, hz2, hz4⟩
      have hev_prod : ∀ᶠ n in atTop,
          0 < schrodingerIVP V (Eseq n) x₀ * deriv (schrodingerIVP V (Eseq n)) x₀ :=
        (htend.1.mul htend.2) (Ioi_mem_nhds hpos)
      obtain ⟨n, hn1, hn2⟩ := (hev_prod.and hev_gt).exists
      have hle := monotoneOn_mul_deriv_of_sub_pos (E := Eseq n) hV_cont
        (fun x hx ↦ by linarith [htail_bd x hx (Eseq n) (hEseq_mem n).1.2])
        hx₀ (le_trans hx₀ hn2.le) hn2.le
      dsimp only at hle; rw [(hzseq_prop n).2.2 (Fin.last k), zero_mul] at hle; linarith
    exact ⟨⟨hE_pos, hE_le⟩, ⟨zk, hzk_mono, hzk_pos, hzk_zero⟩, hnot_kp1, hprod⟩
  have hstep_lt : ∀ m, 1 ≤ m → m + 1 < N → E_shot m < E_shot (m + 1) := fun m hm1 hmN ↦ by
    have hsub : S (m + 1) ⊆ S m := fun E ⟨hE, z, hz1, hz2, hz3⟩ ↦
      ⟨hE, fun i ↦ z i.castSucc, fun _ _ hij ↦ hz1 hij, fun _ ↦ hz2 _, fun _ ↦ hz3 _⟩
    exact lt_of_le_of_ne (csInf_le_csInf ⟨0, fun _ h ↦ h.1.1.le⟩ ⟨E_star, hE_star_S hmN⟩ hsub)
      fun heq ↦ (hS_props m hm1 (by omega)).2.2.1 (heq ▸ (hS_props (m + 1) (by omega) hmN).2.1)
  have hmono_shot : ∀ a b, 1 ≤ a → a < b → b < N → E_shot a < E_shot b := fun a b ha hab hb ↦ by
    induction b, hab using Nat.le_induction with
    | base => exact hstep_lt a ha hb
    | succ c hc ih => exact (ih (by omega)).trans (hstep_lt c (by omega) hb)
  let E : Fin N → ℝ := fun k ↦ if k.val = 0 then 0 else E_shot k.val
  let ψ : Fin N → ℝ → ℝ := fun k ↦ if k.val = 0 then η₀ else schrodingerIVP V (E_shot k.val)
  refine ⟨E, ψ, fun i j hij ↦ ?_, fun _ ↦ by simp [E], fun k ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [E]; split_ifs with hi hj hj
    · exact absurd hj (by omega)
    · exact (hS_props j.val (by omega) j.isLt).1.1
    · exact absurd hj (by omega)
    · exact hmono_shot i.val j.val (by omega) hij j.isLt
  · dsimp only [E]; split_ifs with hk
    · exact hΛ
    · exact (hS_props k.val (by omega) k.isLt).1.2.trans_lt hE_star_mem.2
  · dsimp only [E, ψ]; split_ifs with hk
    · exact ⟨hη₀_eig, hη₀_odd⟩
    · have hp := hS_props k.val (by omega) k.isLt
      refine ⟨⟨contDiff_schrodingerIVP hV_cont _,
        memLp_of_sub_pos_of_nonpos_prod hV_cont hV_even hδ
          (fun x hx ↦ htail_bd x hx _ hp.1.2) hp.2.2.2,
        nontrivial_on_Icc_of_deriv_zero_ne' zero_lt_one (contDiff_schrodingerIVP hV_cont _)
          (by simp [deriv_schrodingerIVP_zero hV_cont]) |>.imp fun _ h ↦ h.2,
        schrodingerOp_schrodingerIVP hV_cont _⟩,
        fun x ↦ schrodingerIVP_neg_of_even hV_cont hV_even _ x⟩

end Papers.arxiv_2406_18296
