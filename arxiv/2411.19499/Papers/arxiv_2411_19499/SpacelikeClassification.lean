module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seher Kaya, Rafael López, "On intrinsic
   rotational surfaces in the Lorentz-Minkowski space", arXiv:2411.19499v1,
   https://arxiv.org/abs/2411.19499. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19499.Basic
public import Papers.arxiv_2411_19499.ConformalFactorODE
public import Papers.arxiv_2411_19499.Enneper
public import Papers.arxiv_2411_19499.MovingFrameCongruence
public import Papers.arxiv_2411_19499.SpacelikeAssociate
public import Papers.arxiv_2411_19499.TwistTheorem
public import Papers.arxiv_2411_19499.WeierstrassSpacelike

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Spacelike Intrinsic Rotational ZMC Surfaces Classification (Section 3.1)

Formalization of Section 3.1 of Seher Kaya and Rafael López, *On intrinsic rotational surfaces in
the Lorentz-Minkowski space* (`arXiv:2411.19499v1`, lines 596–705): moving-frame integration
(`\eqref{eee}`, `\eqref{normal}`), base-curve integration (Lemma 3.5), explicit
spacelike ZMC parametrizations (Theorem 3.6), spacelike Enneper match at
`A = B = a = 1`, explicit Weierstrass models for the omitted `C = 0` and `C < 0` branches, the
complete classification up to homothety and Lorentzian rigid motions, and verified errata witnesses
for Lemma 3.5 (`B = -2a`) and Theorem 3.6 (`C = 0`, `C < 0`).
-/

public section

open scoped BigOperators ContDiff Matrix Topology
open PseudoEuclidean

namespace Papers.arxiv_2411_19499

/-! ### 0. Shared Helpers -/
section Helpers

private lemma hd_rexp (c u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * u)) u := by
  simpa [mul_comm] using ((hasDerivAt_id u).const_mul c).exp
private lemma hd_cexp (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (c * w)) (c * Complex.exp (c * z)) z := by
  simpa [mul_comm] using ((hasDerivAt_id z).const_mul c).cexp
private lemma hd_vec3 {f : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {u : ℝ}
    (h0 : HasDerivAt (fun t ↦ f t 0) (v 0) u) (h1 : HasDerivAt (fun t ↦ f t 1) (v 1) u)
    (h2 : HasDerivAt (fun t ↦ f t 2) (v 2) u) : HasDerivAt f v u := by
  rw [hasDerivAt_pi]; intro k; fin_cases k <;> assumption
private lemma exp_re_im (c u v : ℝ) :
    (Complex.exp ((c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))).re =
        Real.exp (c * u) * Real.cos (c * v) ∧
      (Complex.exp ((c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))).im =
        Real.exp (c * u) * Real.sin (c * v) := by
  rw [show (c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) =
      ((c * u : ℝ) : ℂ) + ((c * v : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add_mul_I, ← Complex.ofReal_exp, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨by ring, by ring⟩
private lemma re_rmul_exp (r c u v : ℝ) :
    (((r : ℂ) * Complex.exp ((c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)))).re =
      r * (Real.exp (c * u) * Real.cos (c * v)) :=
  by rw [Complex.re_ofReal_mul, (exp_re_im c u v).1]
private lemma im_rmul_exp (r c u v : ℝ) :
    (((r : ℂ) * Complex.exp ((c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)))).im =
      r * (Real.exp (c * u) * Real.sin (c * v)) :=
  by rw [Complex.im_ofReal_mul, (exp_re_im c u v).2]
private lemma norm_cexp_r (c u v : ℝ) :
    ‖Complex.exp ((c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I))‖ = Real.exp (c * u) := by
  rw [Complex.norm_exp, show ((c : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I)).re = c * u by simp]
private lemma sign_const_I {I : Set ℝ} (hI : IsOpenInterval I) {f : ℝ → ℝ}
    (hf : ContinuousOn f I) (hne : ∀ u ∈ I, f u ≠ 0) :
    (∀ u ∈ I, 0 < f u) ∨ (∀ u ∈ I, f u < 0) := by
  obtain ⟨u₀, hu₀⟩ := hI.nonempty
  have hord := isPreconnected_iff_ordConnected.mp (hI.isPreconnected.image f hf)
  rcases lt_or_gt_of_ne (hne u₀ hu₀) with hneg | hpos
  · right; intro u hu; by_contra hle
    obtain ⟨w, hwI, hfw⟩ := hord.out ⟨u₀, hu₀, rfl⟩ ⟨u, hu, rfl⟩
      ⟨hneg.le, (lt_of_le_of_ne (not_lt.mp hle) (hne u hu).symm).le⟩; exact hne w hwI hfw
  · left; intro u hu; by_contra hle
    obtain ⟨w, hwI, hfw⟩ := hord.out ⟨u, hu, rfl⟩ ⟨u₀, hu₀, rfl⟩
      ⟨(lt_of_le_of_ne (not_lt.mp hle) (hne u hu)).le, hpos.le⟩; exact hne w hwI hfw
private lemma twist_congr {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ}
    {ρ ρ' α α' l1 l1' l2 l2' : ℝ → ℝ} {δ ε : ℝ} (h : HasTwistOn X N I J ρ δ ε α l1 l2)
    (hρcd : ContDiffOn ℝ 2 ρ' I) (hρ : ∀ u ∈ I, ρ' u = ρ u) (hαcd : ContDiff ℝ ∞ α')
    (hα : ∀ v ∈ J, α' v = α v) (hl1 : ∀ u ∈ I, l1' u = l1 u) (hl2 : ∀ u ∈ I, l2' u = l2 u) :
    HasTwistOn X N I J ρ' δ ε α' l1' l2' := by
  have r := h.isIntrinsicRotational
  exact ⟨⟨r.isOpenInterval_left, r.isOpenInterval_right, r.contDiffOn_X, hρcd,
      fun u hu ↦ by rw [hρ u hu]; exact r.rho_pos hu, r.delta_sq_eq_one, r.eps_sq_eq_one,
      r.not_both_neg_one, fun p hp ↦ by rw [hρ (p 0) hp.1]; exact r.firstFundForm_eq hp⟩,
    fun p hp ↦ h.isUnitNormalAt hp, h.contDiffOn_N, hαcd,
    fun p hp ↦ by rw [h.shapeOp_eq hp, hα (p 1) hp.2, hl1 (p 0) hp.1, hl2 (p 0) hp.1]⟩
private lemma weier_twist_std {F : ℂ → Fin 3 → ℂ} {g f : ℂ → ℂ} {I J : Set ℝ} {ρ : ℝ → ℝ} {a : ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J) (hρ_cd : ContDiffOn ℝ 2 ρ I)
    (hρ_pos : ∀ u ∈ I, 0 < ρ u) (hg : DifferentiableOn ℂ g {z : ℂ | z.re ∈ I ∧ z.im ∈ J})
    (hf : DifferentiableOn ℂ f {z : ℂ | z.re ∈ I ∧ z.im ∈ J})
    (hF : ∀ w ∈ {z : ℂ | z.re ∈ I ∧ z.im ∈ J}, ∀ k,
      HasDerivAt (fun ζ ↦ F ζ k) (spacelikeWeierstrassPhi g f w k) w)
    (hρ_eq : ∀ u ∈ I, ∀ v ∈ J, ‖f ((u : ℂ) + (v : ℂ) * Complex.I)‖ *
        |1 - Complex.normSq (g ((u : ℂ) + (v : ℂ) * Complex.I))| = ρ u)
    (hhopf : ∀ u ∈ I, ∀ v ∈ J, let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
      f z * deriv g z = -(1 / 2 : ℂ) * Complex.exp (2 * (a : ℂ) * z)) :
    HasTwistOn (spacelikeWeierstrassMap F) (spacelikeStereoNormal g) I J ρ 1 1 (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -Real.exp (2 * a * u) / ρ u ^ 2) ∧
      ∀ p ∈ rectDomain I J,
        meanCurv minkowski3Sign (spacelikeWeierstrassMap F) (spacelikeStereoNormal g) p = 0 := by
  have hh := spacelikeWeierstrassMap_hasTwistOn (c := -(1 / 2 : ℝ)) hI hJ hρ_cd hρ_pos hg hf hF
    hρ_eq (fun u hu v hv ↦ by simpa using hhopf u hu v hv)
  rwa [show (fun u ↦ -2 * -(1 / 2 : ℝ) * Real.exp (2 * a * u) / ρ u ^ 2) =
      fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2 from funext fun _ ↦ by ring,
    show (fun u ↦ 2 * -(1 / 2 : ℝ) * Real.exp (2 * a * u) / ρ u ^ 2) =
      fun u ↦ -Real.exp (2 * a * u) / ρ u ^ 2 from funext fun _ ↦ by ring] at hh
private lemma pcf_eq_factor (a A B u : ℝ) (hA : A ≠ 0) :
    paperConformalFactor 1 a A B u =
      Real.exp (2 * a * u) / (2 * A * B * Real.exp (B * u)) *
        (1 - A ^ 2 * Real.exp (2 * B * u)) := by
  rw [paperConformalFactor_def]; set eB := Real.exp (B * u)
  have he2 : Real.exp (2 * B * u) = eB ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have heinv : Real.exp (-B * u) = eB⁻¹ := by rw [neg_mul, Real.exp_neg]
  have hene : eB ≠ 0 := (Real.exp_pos _).ne'
  rw [he2, heinv]; by_cases hB : B = 0; · subst hB; simp
  · field_simp [hA, hB, hene]; ring
private lemma pcf_ne_zero {a A B u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hd : A ^ 2 * Real.exp (2 * B * u) ≠ 1) : paperConformalFactor 1 a A B u ≠ 0 := by
  rw [pcf_eq_factor a A B u hA]
  exact mul_ne_zero (div_ne_zero (Real.exp_pos _).ne'
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hA) hB) (Real.exp_pos _).ne'))
    (sub_ne_zero.mpr hd.symm)
private lemma pcf_sq (a A B u : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    paperConformalFactor 1 a A B u ^ 2 =
      Real.exp ((4 * a - 2 * B) * u) * (A ^ 2 * Real.exp (2 * B * u) - 1) ^ 2 /
        (4 * A ^ 2 * B ^ 2) := by
  rw [pcf_eq_factor a A B u hA]
  have he1 : Real.exp (2 * a * u) ^ 2 = Real.exp ((4 * a - 2 * B) * u) * Real.exp (B * u) ^ 2 := by
    rw [sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have heB : Real.exp (B * u) ≠ 0 := (Real.exp_pos _).ne'
  rw [mul_pow, div_pow, mul_pow, mul_pow, mul_pow, he1]; field_simp [hA, hB, heB]; ring

end Helpers

/-! ### 1. Moving-Frame Integration (`\eqref{eee}`, `\eqref{normal}`) -/
section MovingFrame

/-- First frame vector `E₁(u) = (1 - A² e^{2Bu})⁻¹ (1 + A² e^{2Bu}, 0, 2 A e^{Bu})`. -/
noncomputable def spacelikeFrameE1 (A B u : ℝ) : Fin 3 → ℝ :=
  (1 - A ^ 2 * Real.exp (2 * B * u))⁻¹ •
    ![1 + A ^ 2 * Real.exp (2 * B * u), 0, 2 * A * Real.exp (B * u)]
/-- Definitional unfolding of `spacelikeFrameE1`. -/
theorem spacelikeFrameE1_def (A B u : ℝ) :
    spacelikeFrameE1 A B u = (1 - A ^ 2 * Real.exp (2 * B * u))⁻¹ •
      ![1 + A ^ 2 * Real.exp (2 * B * u), 0, 2 * A * Real.exp (B * u)] := by
  unfold spacelikeFrameE1; rfl
/-- Constant second frame vector `E₂ = (0, 1, 0)` (`\eqref{normal}`). -/
def spacelikeFrameE2 : Fin 3 → ℝ := ![0, 1, 0]
/-- Definitional unfolding of `spacelikeFrameE2`. -/
theorem spacelikeFrameE2_def : spacelikeFrameE2 = ![0, 1, 0] := by unfold spacelikeFrameE2; rfl
/-- Timelike unit normal `E₃(u) = -(1 - A² e^{2Bu})⁻¹ (2 A e^{Bu}, 0, 1 + A² e^{2Bu})`. -/
noncomputable def spacelikeFrameE3 (A B u : ℝ) : Fin 3 → ℝ :=
  -(1 - A ^ 2 * Real.exp (2 * B * u))⁻¹ •
    ![2 * A * Real.exp (B * u), 0, 1 + A ^ 2 * Real.exp (2 * B * u)]
/-- Definitional unfolding of `spacelikeFrameE3`. -/
theorem spacelikeFrameE3_def (A B u : ℝ) :
    spacelikeFrameE3 A B u = -(1 - A ^ 2 * Real.exp (2 * B * u))⁻¹ •
      ![2 * A * Real.exp (B * u), 0, 1 + A ^ 2 * Real.exp (2 * B * u)] := by
  unfold spacelikeFrameE3; rfl
/-- Moving-frame connection coefficient `h(u) = 2 A B e^{Bu} / (1 - A² e^{2Bu})` (`\eqref{eee}`). -/
noncomputable def spacelikeFrameH (A B u : ℝ) : ℝ :=
  2 * A * B * Real.exp (B * u) / (1 - A ^ 2 * Real.exp (2 * B * u))
/-- Definitional unfolding of `spacelikeFrameH`. -/
theorem spacelikeFrameH_def (A B u : ℝ) :
    spacelikeFrameH A B u = 2 * A * B * Real.exp (B * u) / (1 - A ^ 2 * Real.exp (2 * B * u)) := by
  unfold spacelikeFrameH; rfl

/-- Orthonormality and orientation `E₁ ×_L E₂ = E₃` of `\eqref{normal}`. -/
theorem spacelikeFrame_orthonormal {A B u : ℝ} (hd : 1 - A ^ 2 * Real.exp (2 * B * u) ≠ 0) :
    lorentzInner (spacelikeFrameE1 A B u) (spacelikeFrameE1 A B u) = 1 ∧
      lorentzInner spacelikeFrameE2 spacelikeFrameE2 = 1 ∧
      lorentzInner (spacelikeFrameE3 A B u) (spacelikeFrameE3 A B u) = -1 ∧
      lorentzInner (spacelikeFrameE1 A B u) spacelikeFrameE2 = 0 ∧
      lorentzInner (spacelikeFrameE1 A B u) (spacelikeFrameE3 A B u) = 0 ∧
      lorentzInner spacelikeFrameE2 (spacelikeFrameE3 A B u) = 0 ∧
      lorentzCross (spacelikeFrameE1 A B u) spacelikeFrameE2 = spacelikeFrameE3 A B u := by
  set eB := Real.exp (B * u)
  have hexp : Real.exp (2 * B * u) = eB ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp] at hd; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [spacelikeFrameE1_def, lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_apply,
      hexp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; field_simp [hd]; ring
  · rw [spacelikeFrameE2_def, lorentzInner_apply]; norm_num
  · rw [spacelikeFrameE3_def, lorentzInner_smul_left, lorentzInner_smul_right, lorentzInner_apply,
      hexp]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; field_simp [hd]; ring
  · simp [spacelikeFrameE1_def, spacelikeFrameE2_def, lorentzInner_apply]
  · rw [spacelikeFrameE1_def, spacelikeFrameE3_def, lorentzInner_smul_left,
      lorentzInner_smul_right, lorentzInner_apply]; simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  · simp [spacelikeFrameE2_def, spacelikeFrameE3_def, lorentzInner_apply]
  · rw [spacelikeFrameE1_def, spacelikeFrameE2_def, spacelikeFrameE3_def, lorentzCross_smul_left]
    ext k; fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
      smul_eq_mul, lorentzCross_apply_zero, lorentzCross_apply_one, lorentzCross_apply_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> ring

/-- Moving-frame ODE `\eqref{eee}`: `E₁' = -h E₃`, `E₃' = -h E₁`, and `h(u) = e^{2au} / ρ(u)`. -/
theorem spacelikeFrame_ode {a A B u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hd : 1 - A ^ 2 * Real.exp (2 * B * u) ≠ 0) :
    HasDerivAt (spacelikeFrameE1 A B) (-(spacelikeFrameH A B u) • spacelikeFrameE3 A B u) u ∧
      HasDerivAt (spacelikeFrameE3 A B) (-(spacelikeFrameH A B u) • spacelikeFrameE1 A B u) u ∧
      spacelikeFrameH A B u = Real.exp (2 * a * u) / paperConformalFactor 1 a A B u := by
  set eB := Real.exp (B * u)
  have hexp : Real.exp (2 * B * u) = eB ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hd' : 1 - A ^ 2 * eB ^ 2 ≠ 0 := by rwa [← hexp]
  have he2 : HasDerivAt (fun t ↦ Real.exp (2 * B * t)) (2 * B * eB ^ 2) u := by
    rw [← hexp]; exact hd_rexp (2 * B) u
  have hden := (he2.const_mul (A ^ 2)).const_sub 1
  have hq1 : HasDerivAt
      (fun t ↦ (1 + A ^ 2 * Real.exp (2 * B * t)) / (1 - A ^ 2 * Real.exp (2 * B * t)))
      (4 * A ^ 2 * B * eB ^ 2 / (1 - A ^ 2 * eB ^ 2) ^ 2) u :=
    (((he2.const_mul (A ^ 2)).const_add 1).fun_div hden hd).congr_deriv
      (by rw [hexp]; field_simp [hd']; ring)
  have hq2 : HasDerivAt (fun t ↦ (2 * A * Real.exp (B * t)) / (1 - A ^ 2 * Real.exp (2 * B * t)))
      (2 * A * B * eB * (1 + A ^ 2 * eB ^ 2) / (1 - A ^ 2 * eB ^ 2) ^ 2) u :=
    (((hd_rexp B u).const_mul (2 * A)).fun_div hden hd).congr_deriv
      (by rw [hexp]; field_simp [hd']; ring)
  have h0 : ∀ {f : ℝ → ℝ}, (∀ t, f t = 0) → HasDerivAt f 0 u := fun hf ↦
    (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hf)
  refine ⟨hd_vec3 ?_ ?_ ?_, hd_vec3 ?_ ?_ ?_, ?_⟩
  · exact (hq1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp [spacelikeFrameE1_def, div_eq_inv_mul])).congr_deriv (by
      simp only [Pi.smul_apply, smul_eq_mul, spacelikeFrameH_def, spacelikeFrameE3_def,
        Matrix.cons_val_zero, hexp]; field_simp [hd']; ring)
  · exact (h0 fun _ ↦ by simp [spacelikeFrameE1_def]).congr_deriv (by simp [spacelikeFrameE3_def])
  · exact (hq2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp [spacelikeFrameE1_def, div_eq_inv_mul])).congr_deriv (by
      simp only [Pi.smul_apply, smul_eq_mul, spacelikeFrameH_def, spacelikeFrameE3_def,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hexp]; field_simp [hd']; ring)
  · exact (hq2.fun_neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp [spacelikeFrameE3_def, div_eq_inv_mul])).congr_deriv (by
      simp only [Pi.smul_apply, smul_eq_mul, spacelikeFrameH_def, spacelikeFrameE1_def,
        Matrix.cons_val_zero, hexp]; field_simp [hd']; ring)
  · exact (h0 fun _ ↦ by simp [spacelikeFrameE3_def]).congr_deriv (by simp [spacelikeFrameE1_def])
  · exact (hq1.fun_neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by
      simp [spacelikeFrameE3_def, div_eq_inv_mul])).congr_deriv (by
      simp only [Pi.smul_apply, smul_eq_mul, spacelikeFrameH_def, spacelikeFrameE1_def,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hexp]; field_simp [hd']; ring)
  · rw [spacelikeFrameH_def, pcf_eq_factor a A B u hA, hexp]
    have h1 : Real.exp (2 * a * u) ≠ 0 := (Real.exp_pos _).ne'
    have h2 : eB ≠ 0 := (Real.exp_pos _).ne'; field_simp [hA, hB, hd', h1, h2]

end MovingFrame

/-! ### 2. Base Curves (Lemma 3.5) and `B = -2a` Erratum Witness -/
section Lemma35

/-- Base curve `c(u) = X(u, 0)` in the generic case `B ≠ ± 2a` (Lemma 3.5, line 663). -/
noncomputable def spacelikeBaseCurveGen (A B a u : ℝ) : Fin 3 → ℝ :=
  (Real.exp (2 * a * u) / (2 * B)) •
    ![A * Real.exp (B * u) / (2 * a + B) + Real.exp (-B * u) / (A * (2 * a - B)), 0, 1 / a]
/-- Definitional unfolding of `spacelikeBaseCurveGen`. -/
theorem spacelikeBaseCurveGen_def (A B a u : ℝ) :
    spacelikeBaseCurveGen A B a u = (Real.exp (2 * a * u) / (2 * B)) •
      ![A * Real.exp (B * u) / (2 * a + B) + Real.exp (-B * u) / (A * (2 * a - B)), 0, 1 / a] := by
  unfold spacelikeBaseCurveGen; rfl
/-- Base curve `c(u) = X(u, 0)` in the resonant case `B = 2a` (Lemma 3.5, line 664). -/
noncomputable def spacelikeBaseCurvePos (A a u : ℝ) : Fin 3 → ℝ :=
  (Real.exp (2 * a * u) / (4 * a ^ 2)) • ![A * Real.exp (2 * a * u) / 4, 0, 1] +
    (u / (4 * A * a)) • ![1, 0, 0]
/-- Definitional unfolding of `spacelikeBaseCurvePos`. -/
theorem spacelikeBaseCurvePos_def (A a u : ℝ) :
    spacelikeBaseCurvePos A a u =
      (Real.exp (2 * a * u) / (4 * a ^ 2)) • ![A * Real.exp (2 * a * u) / 4, 0, 1] +
        (u / (4 * A * a)) • ![1, 0, 0] := by unfold spacelikeBaseCurvePos; rfl
/-- Corrected base curve `c(u) = X(u, 0)` in the resonant case `B = -2a` (matching Theorem 3.6(3),
line 696, correcting the extraneous `A⁻¹` factor in coordinate `2` of Lemma 3.5 line 665). -/
noncomputable def spacelikeBaseCurveNeg (A a u : ℝ) : Fin 3 → ℝ :=
  ![-(Real.exp (4 * a * u) / (16 * a ^ 2 * A)) - A * u / (4 * a), 0,
    -(Real.exp (2 * a * u) / (4 * a ^ 2))]
/-- Definitional unfolding of `spacelikeBaseCurveNeg`. -/
theorem spacelikeBaseCurveNeg_def (A a u : ℝ) :
    spacelikeBaseCurveNeg A a u =
      ![-(Real.exp (4 * a * u) / (16 * a ^ 2 * A)) - A * u / (4 * a), 0,
        -(Real.exp (2 * a * u) / (4 * a ^ 2))] := by unfold spacelikeBaseCurveNeg; rfl

private lemma rho_smul_E1 {a A B u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hd : 1 - A ^ 2 * Real.exp (2 * B * u) ≠ 0) :
    paperConformalFactor 1 a A B u • spacelikeFrameE1 A B u =
      ![Real.exp (2 * a * u) / (2 * B) * (A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)), 0,
        Real.exp (2 * a * u) / B] := by
  rw [pcf_eq_factor a A B u hA, spacelikeFrameE1_def, smul_smul]; set eB := Real.exp (B * u)
  have he2 : Real.exp (2 * B * u) = eB ^ 2 := by rw [sq, ← Real.exp_add]; congr 1; ring
  have heinv : Real.exp (-B * u) = eB⁻¹ := by rw [neg_mul, Real.exp_neg]
  have hd' : 1 - A ^ 2 * eB ^ 2 ≠ 0 := by rwa [← he2]
  have heB : eB ≠ 0 := (Real.exp_pos _).ne'
  rw [he2, heinv]; ext k; fin_cases k
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    field_simp [hA, hB, hd', heB]; ring
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_zero]
  · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; field_simp [hA, hB, hd', heB]

/-- Lemma 3.5: all three base curves satisfy `c'(u) = ρ(u) E₁(u)`. -/
theorem lemma35_spacelikeBaseCurve_deriv {A B a u : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (ha : a ≠ 0) :
    ((2 * a + B ≠ 0 → 2 * a - B ≠ 0 → 1 - A ^ 2 * Real.exp (2 * B * u) ≠ 0 →
      HasDerivAt (spacelikeBaseCurveGen A B a)
        (paperConformalFactor 1 a A B u • spacelikeFrameE1 A B u) u) ∧
    (1 - A ^ 2 * Real.exp (2 * (2 * a) * u) ≠ 0 →
      HasDerivAt (spacelikeBaseCurvePos A a)
        (paperConformalFactor 1 a A (2 * a) u • spacelikeFrameE1 A (2 * a) u) u) ∧
    (1 - A ^ 2 * Real.exp (2 * (-2 * a) * u) ≠ 0 →
      HasDerivAt (spacelikeBaseCurveNeg A a)
        (paperConformalFactor 1 a A (-2 * a) u • spacelikeFrameE1 A (-2 * a) u) u)) := by
  have he_a : ∀ c₁ c₂ t : ℝ, Real.exp ((c₁ + c₂) * t) = Real.exp (c₁ * t) * Real.exp (c₂ * t) :=
    fun _ _ _ ↦ by rw [← Real.exp_add]; congr 1; ring
  have he_s : ∀ c₁ c₂ t : ℝ, Real.exp ((c₁ - c₂) * t) = Real.exp (c₁ * t) * Real.exp (-c₂ * t) :=
    fun _ _ _ ↦ by rw [← Real.exp_add]; congr 1; ring
  have he4 : ∀ t : ℝ, Real.exp (4 * a * t) = Real.exp (2 * a * t) * Real.exp (2 * a * t) :=
    fun _ ↦ by rw [← Real.exp_add]; congr 1; ring
  have he_neg : Real.exp (-(2 * a) * u) = (Real.exp (2 * a * u))⁻¹ := by rw [neg_mul, Real.exp_neg]
  have he_pos : Real.exp (2 * a * u) ≠ 0 := (Real.exp_pos _).ne'
  have h0 : ∀ {f : ℝ → ℝ}, (∀ t, f t = 0) → HasDerivAt f 0 u := fun hf ↦
    (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Filter.Eventually.of_forall hf)
  refine ⟨fun hp hm hd ↦ ?_, fun hd ↦ ?_, fun hd ↦ ?_⟩
  · rw [rho_smul_E1 hA hB hd]; refine hd_vec3 ?_ (h0 fun _ ↦ by simp [spacelikeBaseCurveGen_def]) ?_
    · refine ((((hd_rexp (2 * a + B) u).const_mul (A / (2 * B * (2 * a + B)))).fun_add
        ((hd_rexp (2 * a - B) u).const_mul (1 / (2 * A * B * (2 * a - B))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp only [spacelikeBaseCurveGen_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            he_a, he_s]; field_simp [hA, hB, hp, hm])).congr_deriv ?_
      simp only [Matrix.cons_val_zero, he_a, he_s]; field_simp [hA, hB, hp, hm]
    · refine (((hd_rexp (2 * a) u).const_mul (1 / (2 * a * B))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp only [spacelikeBaseCurveGen_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]; ring)).congr_deriv ?_
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp [ha, hB]
  · rw [rho_smul_E1 hA (mul_ne_zero two_ne_zero ha) hd]
    refine hd_vec3 ?_ (h0 fun _ ↦ by simp [spacelikeBaseCurvePos_def]) ?_
    · refine ((((hd_rexp (4 * a) u).const_mul (A / (16 * a ^ 2))).fun_add
        ((hasDerivAt_id u).const_mul (1 / (4 * A * a)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp only [spacelikeBaseCurvePos_def, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, he4, id_eq]; ring)).congr_deriv ?_
      simp only [Matrix.cons_val_zero, he4, he_neg]; field_simp [hA, ha, he_pos]; ring
    · refine (((hd_rexp (2 * a) u).const_mul (1 / (4 * a ^ 2))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp only [spacelikeBaseCurvePos_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)).congr_deriv ?_
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp [ha]; ring
  · rw [rho_smul_E1 hA (mul_ne_zero (by norm_num) ha) hd]
    refine hd_vec3 ?_ (h0 fun _ ↦ by simp [spacelikeBaseCurveNeg_def]) ?_
    · refine ((((hd_rexp (4 * a) u).const_mul (-(1 / (16 * a ^ 2 * A)))).fun_sub
        ((hasDerivAt_id u).const_mul (A / (4 * a)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by
          simp only [spacelikeBaseCurveNeg_def, Matrix.cons_val_zero, id_eq]; ring)).congr_deriv ?_
      have hn2 : Real.exp (-2 * a * u) = (Real.exp (2 * a * u))⁻¹ := by
        rw [show -2 * a * u = -(2 * a * u) by ring, Real.exp_neg]
      have hnn2 : Real.exp (-(-2 * a) * u) = Real.exp (2 * a * u) := by congr 1; ring
      simp only [Matrix.cons_val_zero, he4, hn2, hnn2]; field_simp [hA, ha, he_pos]; ring
    · refine (((hd_rexp (2 * a) u).const_mul (-(1 / (4 * a ^ 2)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ by simp only [spacelikeBaseCurveNeg_def,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)).congr_deriv ?_
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp [ha]; ring

/-- Verified erratum witness for Lemma 3.5 (`\label{l35}`, line 665, `B = -2a`): the printed curve
fails `c'(u) = ρ(u) E₁(u)` in coordinate `2` for every `A ≠ 1` (at `A = 2, a = 1, u = 0`, the
derivative is `-1/4` while `(ρ(0) • E₁(0)) 2 = -1/2`). -/
theorem lemma35_neg2a_x3_erratum :
    let cPrinted : ℝ → ℝ → ℝ → Fin 3 → ℝ := fun A a u ↦
      -(Real.exp (2 * a * u) / (4 * a ^ 2 * A)) • ![Real.exp (2 * a * u) / 4, 0, 1] -
        (A * u / (4 * a)) • ![1, 0, 0]
    (∀ (A a u : ℝ), A ≠ 0 → A ≠ 1 → a ≠ 0 → 1 - A ^ 2 * Real.exp (2 * (-2 * a) * u) ≠ 0 →
      deriv (fun t ↦ cPrinted A a t 2) u ≠
        (paperConformalFactor 1 a A (-2 * a) u • spacelikeFrameE1 A (-2 * a) u) 2) ∧
    (deriv (fun t ↦ cPrinted 2 1 t 2) 0 = -(1 / 4 : ℝ) ∧
      (paperConformalFactor 1 1 2 (-2) 0 • spacelikeFrameE1 2 (-2) 0) 2 = -(1 / 2 : ℝ)) := by
  intro cPrinted
  have hderiv : ∀ (A a u : ℝ), A ≠ 0 → a ≠ 0 →
      deriv (fun t ↦ cPrinted A a t 2) u = -(Real.exp (2 * a * u) / (2 * a * A)) :=
    fun A a u hA ha ↦
    (((hd_rexp (2 * a) u).const_mul (-(1 / (4 * a ^ 2 * A)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by simp only [cPrinted, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)).deriv.trans
      (by field_simp [ha, hA]; ring)
  refine ⟨fun A a u hA hA1 ha hd ↦ ?_, by rw [hderiv 2 1 0 (by norm_num) one_ne_zero]; norm_num, ?_⟩
  · rw [hderiv A a u hA ha, rho_smul_E1 hA (mul_ne_zero (by norm_num) ha) hd]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; intro heq
    have hepos : Real.exp (2 * a * u) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [ha, hA, hepos] at heq; exact hA1 (by linarith)
  · rw [show (-2 : ℝ) = -2 * (1 : ℝ) by norm_num,
      rho_smul_E1 (by norm_num) (by norm_num) (by norm_num)]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; norm_num
end Lemma35
/-! ### 3. Theorem 3.6 Explicit Parametrizations and Enneper Match -/
section Theorem36

/-- Theorem 3.6(1) (`\label{t33}`, lines 678–682): spacelike ZMC parametrization (`B ≠ ±2a`). -/
noncomputable def thm36Case1 (A B a : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp ((2 * a - B) * p 0) *
      (A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.cos ((2 * a + B) * p 1) +
        (2 * a + B) * Real.cos ((2 * a - B) * p 1)) / (2 * A * B * (4 * a ^ 2 - B ^ 2)),
    Real.exp ((2 * a - B) * p 0) *
      ((2 * a + B) * Real.sin ((2 * a - B) * p 1) -
        A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.sin ((2 * a + B) * p 1)) /
      (2 * A * B * (4 * a ^ 2 - B ^ 2)),
    Real.exp (2 * a * p 0) * Real.cos (2 * a * p 1) / (2 * a * B)]
/-- Definitional unfolding of `thm36Case1`. -/
theorem thm36Case1_def (A B a : ℝ) (p : Fin 2 → ℝ) :
    thm36Case1 A B a p =
      ![Real.exp ((2 * a - B) * p 0) *
          (A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.cos ((2 * a + B) * p 1) +
            (2 * a + B) * Real.cos ((2 * a - B) * p 1)) / (2 * A * B * (4 * a ^ 2 - B ^ 2)),
        Real.exp ((2 * a - B) * p 0) *
          ((2 * a + B) * Real.sin ((2 * a - B) * p 1) -
            A ^ 2 * (2 * a - B) * Real.exp (2 * B * p 0) * Real.sin ((2 * a + B) * p 1)) /
          (2 * A * B * (4 * a ^ 2 - B ^ 2)),
        Real.exp (2 * a * p 0) * Real.cos (2 * a * p 1) / (2 * a * B)] := by unfold thm36Case1; rfl
/-- Theorem 3.6(2) (`\label{t33}`, lines 687–690): spacelike ZMC parametrization (`B = 2a`). -/
noncomputable def thm36Case2 (A a : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![(A ^ 2 * Real.exp (4 * a * p 0) * Real.cos (4 * a * p 1) + 4 * a * p 0) / (16 * a ^ 2 * A),
    (4 * a * p 1 - A ^ 2 * Real.exp (4 * a * p 0) * Real.sin (4 * a * p 1)) / (16 * a ^ 2 * A),
    Real.exp (2 * a * p 0) * Real.cos (2 * a * p 1) / (4 * a ^ 2)]
/-- Definitional unfolding of `thm36Case2`. -/
theorem thm36Case2_def (A a : ℝ) (p : Fin 2 → ℝ) :
    thm36Case2 A a p =
      ![(A ^ 2 * Real.exp (4 * a * p 0) * Real.cos (4 * a * p 1) + 4 * a * p 0) / (16 * a ^ 2 * A),
        (4 * a * p 1 - A ^ 2 * Real.exp (4 * a * p 0) * Real.sin (4 * a * p 1)) / (16 * a ^ 2 * A),
        Real.exp (2 * a * p 0) * Real.cos (2 * a * p 1) / (4 * a ^ 2)] := by unfold thm36Case2; rfl
/-- Theorem 3.6(3) (`\label{t33}`, lines 695–697): spacelike ZMC parametrization (`B = -2a`). -/
noncomputable def thm36Case3 (A a : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  ![-(Real.exp (4 * a * p 0) * Real.cos (4 * a * p 1) / (16 * a ^ 2 * A)) - A * p 0 / (4 * a),
    A * p 1 / (4 * a) - Real.exp (4 * a * p 0) * Real.sin (4 * a * p 1) / (16 * a ^ 2 * A),
    -(Real.exp (2 * a * p 0) * Real.cos (2 * a * p 1) / (4 * a ^ 2))]
/-- Definitional unfolding of `thm36Case3`. -/
theorem thm36Case3_def (A a : ℝ) (p : Fin 2 → ℝ) :
    thm36Case3 A a p =
      ![-(Real.exp (4 * a * p 0) * Real.cos (4 * a * p 1) / (16 * a ^ 2 * A)) - A * p 0 / (4 * a),
        A * p 1 / (4 * a) - Real.exp (4 * a * p 0) * Real.sin (4 * a * p 1) / (16 * a ^ 2 * A),
        -(Real.exp (2 * a * p 0) * Real.cos (2 * a * p 1) / (4 * a ^ 2))] := by
  unfold thm36Case3; rfl

private noncomputable def t36G (A B : ℝ) (z : ℂ) : ℂ := Complex.exp (-(B : ℂ) * z) / (A : ℂ)
private noncomputable def t36F (A B a : ℝ) (z : ℂ) : ℂ :=
  (A : ℂ) * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) / (2 * (B : ℂ))

private lemma t36_weier_data {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (Differentiable ℂ (t36G A B) ∧ Differentiable ℂ (t36F A B a)) ∧
      (∀ u v : ℝ, ‖t36F A B a ((u : ℂ) + (v : ℂ) * Complex.I)‖ *
        |1 - Complex.normSq (t36G A B ((u : ℂ) + (v : ℂ) * Complex.I))| =
        |paperConformalFactor 1 a A B u|) ∧
      (∀ z : ℂ, t36F A B a z * deriv (t36G A B) z = -(1 / 2 : ℂ) * Complex.exp (2 * (a : ℂ) * z)) ∧
      (∀ z : ℂ, spacelikeWeierstrassPhi (t36G A B) (t36F A B a) z =
        ![(1 / (4 * (A : ℂ) * (B : ℂ))) * ((A : ℂ) ^ 2 * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z)
            + Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z)),
          (Complex.I / (4 * (A : ℂ) * (B : ℂ))) *
            ((A : ℂ) ^ 2 * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) -
              Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z)),
          Complex.exp (2 * (a : ℂ) * z) / (2 * (B : ℂ))]) := by
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hBC : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
  have hg_d : ∀ z, HasDerivAt (t36G A B) (-(B : ℂ) * Complex.exp (-(B : ℂ) * z) / (A : ℂ)) z :=
    fun z ↦ (hd_cexp (-(B : ℂ)) z).div_const (A : ℂ)
  refine ⟨⟨fun z ↦ (hg_d z).differentiableAt, fun z ↦ (((hd_cexp (2 * (a : ℂ) + (B : ℂ)) z)
    |>.const_mul (A : ℂ)).div_const (2 * (B : ℂ))).differentiableAt⟩, ?_, ?_, ?_⟩
  · intro u v; set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I; set eB := Real.exp (B * u)
    have heB_pos : 0 < eB := Real.exp_pos _
    have hnf : ‖t36F A B a z‖ = |A| * (Real.exp (2 * a * u) * eB) / (2 * |B|) := by
      dsimp only [t36F]; rw [show (2 * (a : ℂ) + (B : ℂ)) * z = ((2 * a + B : ℝ) : ℂ) * z by
        push_cast; ring, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        norm_cexp_r, show Real.exp ((2 * a + B) * u) = Real.exp (2 * a * u) * eB by
          rw [← Real.exp_add]; congr 1; ring]; norm_num
    have hng : Complex.normSq (t36G A B z) = (eB ^ 2)⁻¹ / A ^ 2 := by
      dsimp only [t36G]; rw [show -(B : ℂ) * z = ((-B : ℝ) : ℂ) * z by push_cast; ring, map_div₀,
        ← Complex.sq_norm, norm_cexp_r, Complex.normSq_ofReal,
        show Real.exp (-B * u) ^ 2 = (eB ^ 2)⁻¹ by rw [neg_mul, Real.exp_neg, inv_pow]]
      simp only [sq]
    rw [hnf, hng, paperConformalFactor_def,
      show Real.exp (-B * u) = eB⁻¹ by rw [neg_mul, Real.exp_neg], abs_mul, abs_div,
      abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show |A| * (Real.exp (2 * a * u) * eB) / (2 * |B|) * |1 - (eB ^ 2)⁻¹ / A ^ 2| =
        Real.exp (2 * a * u) / (2 * |B|) * (|A| * |eB| * |1 - (eB ^ 2)⁻¹ / A ^ 2|) by
        rw [abs_of_pos heB_pos]; ring]
    congr 1; rw [← abs_mul, ← abs_mul, ← abs_neg]; congr 1; field_simp [hA, heB_pos.ne']; ring
  · intro z; rw [(hg_d z).deriv]; dsimp only [t36F]
    have hexp : Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) * Complex.exp (-(B : ℂ) * z) =
        Complex.exp (2 * (a : ℂ) * z) := by rw [← Complex.exp_add]; congr 1; ring
    field_simp [hAC, hBC]; rw [← hexp]; ring
  · intro z; set eP := Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z)
    set eM := Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z)
    set e0 := Complex.exp (2 * (a : ℂ) * z); set eB := Complex.exp (-(B : ℂ) * z)
    have he1 : eB ^ 2 * eP = eM := by rw [sq, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    have he2 : eB * eP = e0 := by rw [← Complex.exp_add]; congr 1; ring
    ext k; fin_cases k
    · simp only [Fin.zero_eta, spacelikeWeierstrassPhi_zero, t36G, t36F, Matrix.cons_val_zero]
      change 1 / 2 * (1 + (eB / (A : ℂ)) ^ 2) * _ = _; rw [← he1]; field_simp [hAC, hBC]; ring
    · simp only [Fin.mk_one, spacelikeWeierstrassPhi_one, t36G, t36F, Matrix.cons_val_one,
        Matrix.cons_val_zero]; change Complex.I / 2 * (1 - (eB / (A : ℂ)) ^ 2) * _ = _
      rw [← he1]; field_simp [hAC, hBC]; ring
    · simp only [Fin.reduceFinMk, spacelikeWeierstrassPhi_two, t36G, t36F, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      change eB / (A : ℂ) * ((A : ℂ) * eP / (2 * (B : ℂ))) = _; rw [← he2]; field_simp [hAC, hBC]

private noncomputable def t36P1 (A B a : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![(1 / (4 * (A : ℂ) * (B : ℂ))) *
      ((A : ℂ) ^ 2 * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) / (2 * (a : ℂ) + (B : ℂ)) +
        Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z) / (2 * (a : ℂ) - (B : ℂ))),
    (Complex.I / (4 * (A : ℂ) * (B : ℂ))) *
      ((A : ℂ) ^ 2 * Complex.exp ((2 * (a : ℂ) + (B : ℂ)) * z) / (2 * (a : ℂ) + (B : ℂ)) -
        Complex.exp ((2 * (a : ℂ) - (B : ℂ)) * z) / (2 * (a : ℂ) - (B : ℂ))),
    Complex.exp (2 * (a : ℂ) * z) / (4 * (a : ℂ) * (B : ℂ))]
private noncomputable def t36P2 (A a : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![((A : ℂ) ^ 2 * Complex.exp (4 * (a : ℂ) * z) + 4 * (a : ℂ) * z) / (32 * (a : ℂ) ^ 2 * (A : ℂ)),
    Complex.I * ((A : ℂ) ^ 2 * Complex.exp (4 * (a : ℂ) * z) - 4 * (a : ℂ) * z) /
      (32 * (a : ℂ) ^ 2 * (A : ℂ)), Complex.exp (2 * (a : ℂ) * z) / (8 * (a : ℂ) ^ 2)]
private noncomputable def t36P3 (A a : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![-(Complex.exp (4 * (a : ℂ) * z) / (32 * (a : ℂ) ^ 2 * (A : ℂ))) - (A : ℂ) * z / (8 * (a : ℂ)),
    Complex.I * (Complex.exp (4 * (a : ℂ) * z) / (32 * (a : ℂ) ^ 2 * (A : ℂ)) -
      (A : ℂ) * z / (8 * (a : ℂ))), -(Complex.exp (2 * (a : ℂ) * z) / (8 * (a : ℂ) ^ 2))]
private lemma t36P1_hd {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (ha : a ≠ 0) (hp : 2 * a + B ≠ 0)
    (hm : 2 * a - B ≠ 0) (z : ℂ) (k : Fin 3) :
    HasDerivAt (fun w ↦ t36P1 A B a w k) (spacelikeWeierstrassPhi (t36G A B) (t36F A B a) z k) z :=
  by
  rw [(t36_weier_data hA hB).2.2.2 z]
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have hBC : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hpC : 2 * (a : ℂ) + (B : ℂ) ≠ 0 := by exact_mod_cast hp
  have hmC : 2 * (a : ℂ) - (B : ℂ) ≠ 0 := by exact_mod_cast hm
  have h1 := ((hd_cexp (2 * (a : ℂ) + (B : ℂ)) z).const_mul ((A : ℂ) ^ 2)).div_const
    (2 * (a : ℂ) + (B : ℂ))
  have h2 := (hd_cexp (2 * (a : ℂ) - (B : ℂ)) z).div_const (2 * (a : ℂ) - (B : ℂ))
  fin_cases k
  · exact ((h1.fun_add h2).const_mul _).congr_deriv (by
      simp only [Fin.zero_eta, Matrix.cons_val_zero]; field_simp [hAC, hBC, hpC, hmC])
  · exact ((h1.fun_sub h2).const_mul _).congr_deriv (by
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hAC, hBC, hpC, hmC])
  · exact ((hd_cexp (2 * (a : ℂ)) z).div_const _).congr_deriv (by
      simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [haC, hBC]; ring)
private lemma t36P2_hd {A a : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) (z : ℂ) (k : Fin 3) :
    HasDerivAt (fun w ↦ t36P2 A a w k)
      (spacelikeWeierstrassPhi (t36G A (2 * a)) (t36F A (2 * a) a) z k) z := by
  rw [(t36_weier_data hA (mul_ne_zero two_ne_zero ha)).2.2.2 z]
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h4 := (hd_cexp (4 * (a : ℂ)) z).const_mul ((A : ℂ) ^ 2)
  have hl := (hasDerivAt_id z).const_mul (4 * (a : ℂ))
  have hc1 : (2 * (a : ℂ) + 2 * (a : ℂ)) * z = 4 * (a : ℂ) * z := by ring
  have hc2 : (2 * (a : ℂ) - 2 * (a : ℂ)) * z = 0 := by ring
  fin_cases k
  · exact ((h4.fun_add hl).div_const _).congr_deriv (by
      simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.ofReal_mul, Complex.ofReal_ofNat,
        hc1, hc2, Complex.exp_zero]; field_simp [hAC, haC]; ring)
  · exact (((h4.fun_sub hl).const_mul Complex.I).div_const _).congr_deriv (by
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_mul,
        Complex.ofReal_ofNat, hc1, hc2, Complex.exp_zero]; field_simp [hAC, haC]; ring)
  · exact ((hd_cexp (2 * (a : ℂ)) z).div_const _).congr_deriv (by
      simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Complex.ofReal_mul, Complex.ofReal_ofNat]; field_simp [haC]; ring)
private lemma t36P3_hd {A a : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) (z : ℂ) (k : Fin 3) :
    HasDerivAt (fun w ↦ t36P3 A a w k)
      (spacelikeWeierstrassPhi (t36G A (-2 * a)) (t36F A (-2 * a) a) z k) z := by
  rw [(t36_weier_data hA (mul_ne_zero (by norm_num) ha)).2.2.2 z]
  have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have h4 := (hd_cexp (4 * (a : ℂ)) z).div_const (32 * (a : ℂ) ^ 2 * (A : ℂ))
  have hl := ((hasDerivAt_id z).const_mul (A : ℂ)).div_const (8 * (a : ℂ))
  have hc1 : (2 * (a : ℂ) + -(2 * (a : ℂ))) * z = 0 := by ring
  have hc2 : (2 * (a : ℂ) - -(2 * (a : ℂ))) * z = 4 * (a : ℂ) * z := by ring
  fin_cases k
  · exact (h4.fun_neg.fun_sub hl).congr_deriv (by
      simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_ofNat, neg_mul, hc1, hc2, Complex.exp_zero]; field_simp [hAC, haC]; ring)
  · exact ((h4.fun_sub hl).const_mul Complex.I).congr_deriv (by
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_ofNat, neg_mul, hc1, hc2, Complex.exp_zero]
      field_simp [hAC, haC]; ring)
  · exact ((hd_cexp (2 * (a : ℂ)) z).div_const _).fun_neg.congr_deriv (by
      simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]; field_simp [haC]; ring)

private lemma t36C1_eq {A B a : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) (ha : a ≠ 0) (hp : 2 * a + B ≠ 0)
    (hm : 2 * a - B ≠ 0) : thm36Case1 A B a = spacelikeWeierstrassMap (t36P1 A B a) := by
  funext p; ext k; set z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  have hc1 : (2 * (a : ℂ) + (B : ℂ)) * z = ((2 * a + B : ℝ) : ℂ) * z := by push_cast; ring
  have hc2 : (2 * (a : ℂ) - (B : ℂ)) * z = ((2 * a - B : ℝ) : ℂ) * z := by push_cast; ring
  have he : Real.exp ((2 * a + B) * p 0) =
      Real.exp ((2 * a - B) * p 0) * Real.exp (2 * B * p 0) := by rw [← Real.exp_add]; congr 1; ring
  have hdiff : 4 * a ^ 2 - B ^ 2 = (2 * a + B) * (2 * a - B) := by ring
  fin_cases k
  · simp only [Fin.zero_eta, thm36Case1_def, spacelikeWeierstrassMap_apply, t36P1,
      Matrix.cons_val_zero]
    rw [show (1 / (4 * (A : ℂ) * (B : ℂ))) * _ = ((1 / (4 * A * B) : ℝ) : ℂ) *
        (((A ^ 2 / (2 * a + B) : ℝ) : ℂ) * Complex.exp (((2 * a + B : ℝ) : ℂ) * z) +
          (((2 * a - B)⁻¹ : ℝ) : ℂ) * Complex.exp (((2 * a - B : ℝ) : ℂ) * z)) by
      rw [← hc1, ← hc2]; push_cast; ring, Complex.re_ofReal_mul, Complex.add_re, re_rmul_exp,
      re_rmul_exp, he, hdiff]; field_simp [hA, hB, hp, hm]; ring
  · simp only [Fin.mk_one, thm36Case1_def, spacelikeWeierstrassMap_apply, t36P1,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show (Complex.I / (4 * (A : ℂ) * (B : ℂ))) * _ = ((1 / (4 * A * B) : ℝ) : ℂ) * (Complex.I *
        (((A ^ 2 / (2 * a + B) : ℝ) : ℂ) * Complex.exp (((2 * a + B : ℝ) : ℂ) * z) -
          (((2 * a - B)⁻¹ : ℝ) : ℂ) * Complex.exp (((2 * a - B : ℝ) : ℂ) * z))) by
      rw [← hc1, ← hc2]; push_cast; ring, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.sub_im,
      im_rmul_exp, im_rmul_exp, he, hdiff]; field_simp [hA, hB, hp, hm]; ring
  · simp only [Fin.reduceFinMk, thm36Case1_def, spacelikeWeierstrassMap_apply, t36P1,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [show Complex.exp (2 * (a : ℂ) * z) / (4 * (a : ℂ) * (B : ℂ)) =
      (((4 * a * B)⁻¹ : ℝ) : ℂ) * Complex.exp (((2 * a : ℝ) : ℂ) * z) by push_cast; ring,
      re_rmul_exp]; field_simp [ha, hB]; ring
private lemma t36C2_eq {A a : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) :
    thm36Case2 A a = spacelikeWeierstrassMap (t36P2 A a) := by
  funext p; ext k; set z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  have hzr : z.re = p 0 := by simp [z]
  have hzi : z.im = p 1 := by simp [z]
  fin_cases k
  · simp only [Fin.zero_eta, thm36Case2_def, spacelikeWeierstrassMap_apply, t36P2,
      Matrix.cons_val_zero]
    rw [show ((A : ℂ) ^ 2 * Complex.exp (4 * (a : ℂ) * z) + 4 * (a : ℂ) * z) / _ =
      ((A ^ 2 / (32 * a ^ 2 * A) : ℝ) : ℂ) * Complex.exp (((4 * a : ℝ) : ℂ) * z) +
        ((4 * a / (32 * a ^ 2 * A) : ℝ) : ℂ) * z by push_cast; ring,
      Complex.add_re, re_rmul_exp, Complex.re_ofReal_mul, hzr]; field_simp [hA, ha]; ring
  · simp only [Fin.mk_one, thm36Case2_def, spacelikeWeierstrassMap_apply, t36P2,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show Complex.I * ((A : ℂ) ^ 2 * Complex.exp (4 * (a : ℂ) * z) - 4 * (a : ℂ) * z) / _ =
      Complex.I * (((A ^ 2 / (32 * a ^ 2 * A) : ℝ) : ℂ) * Complex.exp (((4 * a : ℝ) : ℂ) * z) -
        ((4 * a / (32 * a ^ 2 * A) : ℝ) : ℂ) * z) by push_cast; ring,
      Complex.I_mul_re, Complex.sub_im, im_rmul_exp, Complex.im_ofReal_mul, hzi]
    field_simp [hA, ha]; ring
  · simp only [Fin.reduceFinMk, thm36Case2_def, spacelikeWeierstrassMap_apply, t36P2,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [show Complex.exp (2 * (a : ℂ) * z) / (8 * (a : ℂ) ^ 2) =
      (((8 * a ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((2 * a : ℝ) : ℂ) * z) by push_cast; ring,
      re_rmul_exp]; field_simp [ha]; ring
private lemma t36C3_eq {A a : ℝ} (hA : A ≠ 0) (ha : a ≠ 0) :
    thm36Case3 A a = spacelikeWeierstrassMap (t36P3 A a) := by
  funext p; ext k; set z : ℂ := (p 0 : ℂ) + (p 1 : ℂ) * Complex.I
  have hzr : z.re = p 0 := by simp [z]
  have hzi : z.im = p 1 := by simp [z]
  have he4 : Complex.exp (4 * (a : ℂ) * z) / (32 * (a : ℂ) ^ 2 * (A : ℂ)) =
      (((32 * a ^ 2 * A)⁻¹ : ℝ) : ℂ) * Complex.exp (((4 * a : ℝ) : ℂ) * z) := by push_cast; ring
  have hlin : (A : ℂ) * z / (8 * (a : ℂ)) = ((A / (8 * a) : ℝ) : ℂ) * z := by push_cast; ring
  fin_cases k
  · simp only [Fin.zero_eta, thm36Case3_def, spacelikeWeierstrassMap_apply, t36P3,
      Matrix.cons_val_zero]
    rw [Complex.sub_re, Complex.neg_re, he4, hlin, re_rmul_exp, Complex.re_ofReal_mul, hzr]
    field_simp [hA, ha]; ring
  · simp only [Fin.mk_one, thm36Case3_def, spacelikeWeierstrassMap_apply, t36P3,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [Complex.I_mul_re, Complex.sub_im, he4, hlin, im_rmul_exp, Complex.im_ofReal_mul, hzi]
    field_simp [hA, ha]; ring
  · simp only [Fin.reduceFinMk, thm36Case3_def, spacelikeWeierstrassMap_apply, t36P3,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [Complex.neg_re, show Complex.exp (2 * (a : ℂ) * z) / (8 * (a : ℂ) ^ 2) =
      (((8 * a ^ 2)⁻¹ : ℝ) : ℂ) * Complex.exp (((2 * a : ℝ) : ℂ) * z) by push_cast; ring,
      re_rmul_exp]; field_simp [ha]; ring
private lemma t36_weier_twist {F : ℂ → Fin 3 → ℂ} {A B a : ℝ} {I J : Set ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J) (hA : A ≠ 0) (hB : B ≠ 0)
    (hd : ∀ u ∈ I, A ^ 2 * Real.exp (2 * B * u) ≠ 1)
    (hF : ∀ z k,
      HasDerivAt (fun w ↦ F w k) (spacelikeWeierstrassPhi (t36G A B) (t36F A B a) z k) z) :
    HasTwistOn (spacelikeWeierstrassMap F)
        (spacelikeStereoNormal (fun z ↦ Complex.exp (-(B : ℂ) * z) / (A : ℂ)))
        I J (fun u ↦ |paperConformalFactor 1 a A B u|) 1 1 (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / paperConformalFactor 1 a A B u ^ 2)
        (fun u ↦ -Real.exp (2 * a * u) / paperConformalFactor 1 a A B u ^ 2) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (spacelikeWeierstrassMap F)
        (spacelikeStereoNormal (fun z ↦ Complex.exp (-(B : ℂ) * z) / (A : ℂ))) p = 0 := by
  obtain ⟨⟨hg_d, hf_d⟩, hρ_eq, hhopf, _⟩ := t36_weier_data (a := a) hA hB
  have hcd_abs : ContDiffOn ℝ 2 (fun u ↦ |paperConformalFactor 1 a A B u|) I := by
    have hcd : ContDiffOn ℝ 2 (paperConformalFactor 1 a A B) I :=
      ((contDiff_paperConformalFactor 1 a A B).of_le (by simp)).contDiffOn
    rcases sign_const_I hI hcd.continuousOn (fun u hu ↦ pcf_ne_zero hA hB (hd u hu)) with hp | hn
    · exact hcd.congr fun u hu ↦ abs_of_pos (hp u hu)
    · exact hcd.neg.congr fun u hu ↦ abs_of_neg (hn u hu)
  have hh := weier_twist_std (F := F) (g := t36G A B) (f := t36F A B a) (a := a) hI hJ hcd_abs
    (fun u hu ↦ abs_pos.mpr (pcf_ne_zero hA hB (hd u hu))) hg_d.differentiableOn
    hf_d.differentiableOn (fun w _ k ↦ hF w k) (fun u _ v _ ↦ hρ_eq u v)
    (fun u _ v _ ↦ hhopf ((u : ℂ) + (v : ℂ) * Complex.I))
  have hg : t36G A B = fun z ↦ Complex.exp (-(B : ℂ) * z) / (A : ℂ) := rfl
  rw [hg] at hh; simpa only [sq_abs] using hh

/-- Theorem 3.6(1) (`\label{t33}`, `B ≠ ± 2a`): base-curve match, first fundamental form,
`HasTwistOn`, and zero mean curvature on any open rectangle `I × J` with `A² e^{2Bu} ≠ 1`. -/
theorem thm36Case1_properties {A B a : ℝ} {I J : Set ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hA : A ≠ 0) (hB : B ≠ 0) (ha : a ≠ 0) (hp : 2 * a + B ≠ 0) (hm : 2 * a - B ≠ 0)
    (hd : ∀ u ∈ I, A ^ 2 * Real.exp (2 * B * u) ≠ 1) :
    (∀ u : ℝ, thm36Case1 A B a (uvVec u 0) = spacelikeBaseCurveGen A B a u) ∧
      (∀ p ∈ rectDomain I J,
        firstFundForm minkowski3Sign (thm36Case1 A B a) p =
          (|paperConformalFactor 1 a A B (p 0)|) ^ 2 • Matrix.diagonal ![1, 1] ∧
        firstFundForm minkowski3Sign (thm36Case1 A B a) p =
          (Real.exp ((4 * a - 2 * B) * p 0) * (A ^ 2 * Real.exp (2 * B * p 0) - 1) ^ 2 /
            (4 * A ^ 2 * B ^ 2)) • Matrix.diagonal ![1, 1]) ∧
      HasTwistOn (thm36Case1 A B a)
        (spacelikeStereoNormal (fun z ↦ Complex.exp (-(B : ℂ) * z) / (A : ℂ)))
        I J (fun u ↦ |paperConformalFactor 1 a A B u|) 1 1 (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / paperConformalFactor 1 a A B u ^ 2)
        (fun u ↦ -Real.exp (2 * a * u) / paperConformalFactor 1 a A B u ^ 2) ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (thm36Case1 A B a)
        (spacelikeStereoNormal (fun z ↦ Complex.exp (-(B : ℂ) * z) / (A : ℂ))) p = 0) := by
  obtain ⟨htwist, hH⟩ := t36_weier_twist hI hJ hA hB hd (fun z k ↦ t36P1_hd hA hB ha hp hm z k)
  rw [← t36C1_eq hA hB ha hp hm] at htwist hH
  refine ⟨fun u ↦ ?_, fun p hp' ↦ let hff := htwist.isIntrinsicRotational.firstFundForm_eq hp'
      ⟨hff, by rw [hff, sq_abs, pcf_sq a A B (p 0) hA hB]⟩, htwist, hH⟩
  ext k; fin_cases k
  · simp only [Fin.zero_eta, thm36Case1_def, spacelikeBaseCurveGen_def, uvVec_zero, uvVec_one,
      mul_zero, Real.cos_zero, mul_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    rw [show Real.exp ((2 * a - B) * u) * (A ^ 2 * (2 * a - B) * Real.exp (2 * B * u) +
        (2 * a + B)) / (2 * A * B * (4 * a ^ 2 - B ^ 2)) = (A ^ 2 * (2 * a - B) *
        (Real.exp ((2 * a - B) * u) * Real.exp (2 * B * u)) + (2 * a + B) *
        Real.exp ((2 * a - B) * u)) / (2 * A * B * ((2 * a + B) * (2 * a - B))) by ring,
      show Real.exp ((2 * a - B) * u) * Real.exp (2 * B * u) = Real.exp (2 * a * u) *
        Real.exp (B * u) by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring,
      show Real.exp ((2 * a - B) * u) = Real.exp (2 * a * u) * Real.exp (-B * u) by
        rw [← Real.exp_add]; congr 1; ring]; field_simp [hA, hB, hp, hm]
  · simp [thm36Case1_def, spacelikeBaseCurveGen_def]
  · simp only [Fin.reduceFinMk, thm36Case1_def, spacelikeBaseCurveGen_def, uvVec_zero, uvVec_one,
      mul_zero, Real.cos_zero, mul_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring

/-- Theorem 3.6(2) (`\label{t33}`, `B = 2a`): base-curve match, first fundamental form,
`HasTwistOn`, and zero mean curvature on any open rectangle `I × J` with `A² e^{4au} ≠ 1`. -/
theorem thm36Case2_properties {A a : ℝ} {I J : Set ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hA : A ≠ 0) (ha : a ≠ 0) (hd : ∀ u ∈ I, A ^ 2 * Real.exp (2 * (2 * a) * u) ≠ 1) :
    (∀ u : ℝ, thm36Case2 A a (uvVec u 0) = spacelikeBaseCurvePos A a u) ∧
      (∀ p ∈ rectDomain I J,
        firstFundForm minkowski3Sign (thm36Case2 A a) p =
          (|paperConformalFactor 1 a A (2 * a) (p 0)|) ^ 2 • Matrix.diagonal ![1, 1] ∧
        firstFundForm minkowski3Sign (thm36Case2 A a) p =
          ((A ^ 2 * Real.exp (4 * a * p 0) - 1) ^ 2 / (16 * a ^ 2 * A ^ 2)) •
            Matrix.diagonal ![1, 1]) ∧
      HasTwistOn (thm36Case2 A a)
        (spacelikeStereoNormal (fun z ↦ Complex.exp (-((2 * a : ℝ) : ℂ) * z) / (A : ℂ)))
        I J (fun u ↦ |paperConformalFactor 1 a A (2 * a) u|) 1 1 (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / paperConformalFactor 1 a A (2 * a) u ^ 2)
        (fun u ↦ -Real.exp (2 * a * u) / paperConformalFactor 1 a A (2 * a) u ^ 2) ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (thm36Case2 A a)
        (spacelikeStereoNormal (fun z ↦ Complex.exp (-((2 * a : ℝ) : ℂ) * z) / (A : ℂ))) p = 0) :=
  by
  have h2a : 2 * a ≠ 0 := mul_ne_zero two_ne_zero ha
  obtain ⟨htwist, hH⟩ := t36_weier_twist hI hJ hA h2a hd (fun z k ↦ t36P2_hd hA ha z k)
  rw [← t36C2_eq hA ha] at htwist hH
  refine ⟨fun u ↦ ?_, fun p hp' ↦ ?_, htwist, hH⟩
  · ext k; fin_cases k
    · simp only [Fin.zero_eta, thm36Case2_def, spacelikeBaseCurvePos_def, uvVec_zero, uvVec_one,
        mul_zero, Real.cos_zero, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      rw [show Real.exp (4 * a * u) = Real.exp (2 * a * u) * Real.exp (2 * a * u) by
        rw [← Real.exp_add]; congr 1; ring]; field_simp [hA, ha]; ring
    · simp [thm36Case2_def, spacelikeBaseCurvePos_def]
    · simp only [Fin.reduceFinMk, thm36Case2_def, spacelikeBaseCurvePos_def, uvVec_zero, uvVec_one,
        mul_zero, Real.cos_zero, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  · have hff := htwist.isIntrinsicRotational.firstFundForm_eq hp'
    refine ⟨hff, ?_⟩; rw [hff, sq_abs, pcf_sq a A (2 * a) (p 0) hA h2a]; congr 1
    rw [show (4 * a - 2 * (2 * a)) * p 0 = 0 by ring, Real.exp_zero, one_mul,
      show 2 * (2 * a) * p 0 = 4 * a * p 0 by ring]; ring

/-- Theorem 3.6(3) (`\label{t33}`, `B = -2a`): base-curve match, first fundamental form,
`HasTwistOn`, and zero mean curvature on any open rectangle `I × J` with `A² e^{-4au} ≠ 1`. -/
theorem thm36Case3_properties {A a : ℝ} {I J : Set ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hA : A ≠ 0) (ha : a ≠ 0) (hd : ∀ u ∈ I, A ^ 2 * Real.exp (2 * (-2 * a) * u) ≠ 1) :
    (∀ u : ℝ, thm36Case3 A a (uvVec u 0) = spacelikeBaseCurveNeg A a u) ∧
      (∀ p ∈ rectDomain I J,
        firstFundForm minkowski3Sign (thm36Case3 A a) p =
          (|paperConformalFactor 1 a A (-2 * a) (p 0)|) ^ 2 • Matrix.diagonal ![1, 1] ∧
        firstFundForm minkowski3Sign (thm36Case3 A a) p =
          ((A ^ 2 - Real.exp (4 * a * p 0)) ^ 2 / (16 * a ^ 2 * A ^ 2)) •
            Matrix.diagonal ![1, 1]) ∧
      HasTwistOn (thm36Case3 A a)
        (spacelikeStereoNormal (fun z ↦ Complex.exp (-((-2 * a : ℝ) : ℂ) * z) / (A : ℂ)))
        I J (fun u ↦ |paperConformalFactor 1 a A (-2 * a) u|) 1 1 (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / paperConformalFactor 1 a A (-2 * a) u ^ 2)
        (fun u ↦ -Real.exp (2 * a * u) / paperConformalFactor 1 a A (-2 * a) u ^ 2) ∧
      (∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (thm36Case3 A a)
        (spacelikeStereoNormal (fun z ↦ Complex.exp (-((-2 * a : ℝ) : ℂ) * z) / (A : ℂ))) p = 0) :=
  by
  have hn2a : -2 * a ≠ 0 := mul_ne_zero (by norm_num) ha
  obtain ⟨htwist, hH⟩ := t36_weier_twist hI hJ hA hn2a hd (fun z k ↦ t36P3_hd hA ha z k)
  rw [← t36C3_eq hA ha] at htwist hH
  refine ⟨fun u ↦ by ext k; fin_cases k <;> simp [thm36Case3_def, spacelikeBaseCurveNeg_def],
    fun p hp' ↦ ?_, htwist, hH⟩
  have hff := htwist.isIntrinsicRotational.firstFundForm_eq hp'
  refine ⟨hff, ?_⟩; rw [hff, sq_abs, pcf_sq a A (-2 * a) (p 0) hA hn2a]; congr 1
  have he8 : Real.exp ((4 * a - 2 * (-2 * a)) * p 0) = Real.exp (4 * a * p 0) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have he0 : Real.exp (4 * a * p 0) * Real.exp (2 * (-2 * a) * p 0) = 1 := by
    rw [← Real.exp_add, show 4 * a * p 0 + 2 * (-2 * a) * p 0 = 0 by ring, Real.exp_zero]
  rw [he8, ← mul_pow, show Real.exp (4 * a * p 0) * (A ^ 2 * Real.exp (2 * (-2 * a) * p 0) - 1) =
    A ^ 2 - Real.exp (4 * a * p 0) by linear_combination A ^ 2 * he0]; ring

/-- Section 3.1 (line 704): at `A = B = a = 1`, `thm36Case1 1 1 1` matches `spacelikeEnneper` up
to homothety `2` and the `O(2, 1)` reflection `diag(1, -1, -1)`. -/
theorem thm36Case1_enneper_match :
    IsLorentzOrthogonal (Matrix.diagonal ![1, -1, -1]) ∧
      ∀ p : Fin 2 → ℝ,
        (2 : ℝ) • thm36Case1 1 1 1 p =
          (Matrix.diagonal ![1, -1, -1]).mulVec (spacelikeEnneper p) := by
  refine ⟨by rw [isLorentzOrthogonal_iff_matrix, minkowski3MetricMat_def]
             ext i j; fin_cases i <;> fin_cases j <;> simp, fun p ↦ ?_⟩
  have h1 : (2 * (1 : ℝ) - 1) * p 0 = p 0 := by ring
  have h2 : (2 * (1 : ℝ) + 1) * p 1 = 3 * p 1 := by ring
  have h3 : (2 * (1 : ℝ) - 1) * p 1 = p 1 := by ring
  have h4 : 2 * (1 : ℝ) * p 0 = 2 * p 0 := by ring
  have h5 : 2 * (1 : ℝ) * p 1 = 2 * p 1 := by ring
  ext k; fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      thm36Case1_def, spacelikeEnneper_def, Matrix.mulVec_diagonal, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h1, h2, h3,
      h4, h5] <;> ring
end Theorem36
/-! ### 4. Omitted `C = 0` and `C < 0` Branches, Complete Classification, and Erratum Witness -/
section OmittedBranchesAndClassification

private noncomputable def zeroBranchPrim (a s c₀ : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  let α : ℂ := 2 * (a : ℂ); let w : ℂ := (s : ℂ) * z + (c₀ : ℂ)
  let p0 : ℂ := 1 / α; let p1 : ℂ := w / α - (s : ℂ) / α ^ 2
  let p2 : ℂ := w ^ 2 / α - 2 * (s : ℂ) * w / α ^ 2 + 2 / α ^ 3
  ![((s : ℂ) / 4) * (p0 + p2) * Complex.exp (α * z),
    (Complex.I * (s : ℂ) / 2) * p1 * Complex.exp (α * z),
    ((s : ℂ) / 4) * (p0 - p2) * Complex.exp (α * z)]
/-- Explicit spacelike ZMC surface model realizing the `C = 0` branch `e^{2au} (s u + c₀)`. -/
noncomputable def spacelikeZeroBranchModel (a s c₀ : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  spacelikeWeierstrassMap (zeroBranchPrim a s c₀) p
/-- Definitional unfolding of `spacelikeZeroBranchModel`. -/
theorem spacelikeZeroBranchModel_def (a s c₀ : ℝ) (p : Fin 2 → ℝ) :
    spacelikeZeroBranchModel a s c₀ p =
      spacelikeWeierstrassMap (fun z ↦
        let α : ℂ := 2 * (a : ℂ); let w : ℂ := (s : ℂ) * z + (c₀ : ℂ)
        let p0 : ℂ := 1 / α; let p1 : ℂ := w / α - (s : ℂ) / α ^ 2
        let p2 : ℂ := w ^ 2 / α - 2 * (s : ℂ) * w / α ^ 2 + 2 / α ^ 3
        ![((s : ℂ) / 4) * (p0 + p2) * Complex.exp (α * z),
          (Complex.I * (s : ℂ) / 2) * p1 * Complex.exp (α * z),
          ((s : ℂ) / 4) * (p0 - p2) * Complex.exp (α * z)]) p := by
  unfold spacelikeZeroBranchModel zeroBranchPrim; rfl

/-- `spacelikeZeroBranchModel a s c₀` satisfies `HasTwistOn` with `ρ(u) = e^{2au} (s u + c₀)`,
twist `v ↦ a v`, principal curvatures `± e^{2au} / ρ(u)²`, and `meanCurv = 0`. -/
theorem spacelikeZeroBranchModel_hasTwistOn {a s c₀ : ℝ} {I J : Set ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (ha : a ≠ 0) (hs : s ^ 2 = 1) (hpos : ∀ u ∈ I, 0 < s * u + c₀) :
    let g : ℂ → ℂ := fun z ↦ (1 - ((s : ℂ) * z + (c₀ : ℂ))) / (1 + ((s : ℂ) * z + (c₀ : ℂ)))
    let ρ : ℝ → ℝ := fun u ↦ Real.exp (2 * a * u) * (s * u + c₀)
    HasTwistOn (spacelikeZeroBranchModel a s c₀) (spacelikeStereoNormal g)
        I J ρ 1 1 (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -Real.exp (2 * a * u) / ρ u ^ 2) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (spacelikeZeroBranchModel a s c₀)
        (spacelikeStereoNormal g) p = 0 := by
  intro g ρ
  set f : ℂ → ℂ := fun z ↦ ((s : ℂ) / 4) * (1 + ((s : ℂ) * z + (c₀ : ℂ))) ^ 2 *
    Complex.exp (2 * (a : ℂ) * z)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hden_ne : ∀ z : ℂ, z.re ∈ I → 1 + ((s : ℂ) * z + (c₀ : ℂ)) ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.ofReal_re,
      Complex.zero_re] at hre; linarith [hpos z.re hz]
  have hw_d : ∀ z : ℂ, HasDerivAt (fun ζ : ℂ ↦ (s : ℂ) * ζ + (c₀ : ℂ)) (s : ℂ) z := fun z ↦ by
    simpa using ((hasDerivAt_id z).const_mul (s : ℂ)).add_const (c₀ : ℂ)
  have hg_d : ∀ z : ℂ, z.re ∈ I →
      HasDerivAt g (-(2 * (s : ℂ)) / (1 + ((s : ℂ) * z + (c₀ : ℂ))) ^ 2) z := fun z hz ↦
    (((hw_d z).const_sub 1).fun_div ((hw_d z).const_add 1) (hden_ne z hz)).congr_deriv (by ring)
  rw [show spacelikeZeroBranchModel a s c₀ = spacelikeWeierstrassMap (zeroBranchPrim a s c₀) from
    funext fun p ↦ spacelikeZeroBranchModel_def a s c₀ p]
  refine weier_twist_std (f := f) hI hJ
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      ((contDiff_const.mul contDiff_id).add contDiff_const)).contDiffOn
    (fun u hu ↦ mul_pos (Real.exp_pos _) (hpos u hu))
    (fun z hz ↦ (hg_d z hz.1).differentiableAt.differentiableWithinAt)
    (Differentiable.differentiableOn fun z ↦ (((((hw_d z).const_add 1).fun_pow 2).const_mul
      ((s : ℂ) / 4)).fun_mul (hd_cexp (2 * (a : ℂ)) z)).differentiableAt) ?_ ?_ ?_
  · intro z hz k; set α : ℂ := 2 * (a : ℂ); set w : ℂ := (s : ℂ) * z + (c₀ : ℂ)
    have hαC : α ≠ 0 := mul_ne_zero two_ne_zero haC; have h1w : 1 + w ≠ 0 := hden_ne z hz.1
    have he_d := hd_cexp α z; have hp1_d := ((hw_d z).div_const α).sub_const ((s : ℂ) / α ^ 2)
    have hp2_d := ((((hw_d z).fun_pow 2).div_const α).fun_sub
      (((hw_d z).const_mul (2 * (s : ℂ))).div_const (α ^ 2))).add_const (2 / α ^ 3)
    fin_cases k
    · refine (((hp2_d.const_add (1 / α)).const_mul ((s : ℂ) / 4)).fun_mul he_d).congr_deriv ?_
      simp only [Fin.zero_eta, spacelikeWeierstrassPhi_zero, g, f]
      have hr : (1 / 2 : ℂ) * (1 + ((1 - w) / (1 + w)) ^ 2) *
          ((s : ℂ) / 4 * (1 + w) ^ 2 * Complex.exp (α * z)) =
          ((s : ℂ) / 4) * (1 + w ^ 2) * Complex.exp (α * z) := by field_simp [h1w]; ring
      change _ = (1 / 2 : ℂ) * (1 + ((1 - w) / (1 + w)) ^ 2) *
        ((s : ℂ) / 4 * (1 + w) ^ 2 * Complex.exp (α * z))
      rw [hr]; field_simp [hαC]; linear_combination (2 * (s : ℂ)) * hsC.symm
    · refine ((hp1_d.const_mul (Complex.I * (s : ℂ) / 2)).fun_mul he_d).congr_deriv ?_
      simp only [Fin.mk_one, spacelikeWeierstrassPhi_one, g, f]
      change _ = (Complex.I / 2) * (1 - ((1 - w) / (1 + w)) ^ 2) *
        ((s : ℂ) / 4 * (1 + w) ^ 2 * Complex.exp (α * z))
      field_simp [h1w, hαC]; ring
    · refine (((hp2_d.const_sub (1 / α)).const_mul ((s : ℂ) / 4)).fun_mul he_d).congr_deriv ?_
      simp only [Fin.reduceFinMk, spacelikeWeierstrassPhi_two, g, f]
      have hr : ((1 - w) / (1 + w)) * ((s : ℂ) / 4 * (1 + w) ^ 2 * Complex.exp (α * z)) =
          ((s : ℂ) / 4) * (1 - w ^ 2) * Complex.exp (α * z) := by field_simp [h1w]; ring
      change _ = ((1 - w) / (1 + w)) * ((s : ℂ) / 4 * (1 + w) ^ 2 * Complex.exp (α * z))
      rw [hr]; field_simp [hαC]; linear_combination -(2 * (s : ℂ)) * hsC.symm
  · intro u hu v _
    set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I; set w : ℂ := (s : ℂ) * z + (c₀ : ℂ)
    have hns : 0 < Complex.normSq (1 + w) :=
      Complex.normSq_pos.mpr (hden_ne z (by simpa [z] using hu))
    have hd_ns : Complex.normSq (1 + w) - Complex.normSq (1 - w) = 4 * (s * u + c₀) := by
      have hw_re : w.re = s * u + c₀ := by simp [w, z]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.one_re, Complex.one_im, hw_re]; ring
    have h1g : 1 - Complex.normSq (g z) = 4 * (s * u + c₀) / Complex.normSq (1 + w) := by
      dsimp only [g]; rw [map_div₀, one_sub_div hns.ne', hd_ns]
    have hs_abs : |s| = 1 := by nlinarith [sq_abs s, hs, abs_nonneg s]
    have hnf : ‖f z‖ = (1 / 4 : ℝ) * Complex.normSq (1 + w) * Real.exp (2 * a * u) := by
      have hc : 2 * (a : ℂ) * z = ((2 * a : ℝ) : ℂ) * z := by push_cast; ring
      dsimp only [f]; rw [hc, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real,
        Complex.sq_norm, norm_cexp_r]; norm_num [hs_abs]; ring
    rw [hnf, h1g, abs_of_pos (div_pos (mul_pos (by norm_num) (hpos u hu)) hns)]
    dsimp only [ρ]; field_simp [hns.ne']
  · intro u hu v _ z
    have h1w : 1 + ((s : ℂ) * z + (c₀ : ℂ)) ≠ 0 := hden_ne z (by simpa [z] using hu)
    rw [(hg_d z (by simpa [z] using hu)).deriv]; dsimp only [f]
    field_simp [h1w]; linear_combination (4 : ℂ) * hsC.symm

private noncomputable def negBranchPrim (a μ φ : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  let w : ℂ := (μ : ℂ) * z - (φ : ℂ); let D : ℂ := 4 * (a : ℂ) ^ 2 + (μ : ℂ) ^ 2
  ![-(1 / (4 * (a : ℂ) * (μ : ℂ))) * Complex.exp (2 * (a : ℂ) * z),
    -(Complex.I / (2 * (μ : ℂ) * D)) * (2 * (a : ℂ) * Complex.cos w + (μ : ℂ) * Complex.sin w) *
      Complex.exp (2 * (a : ℂ) * z),
    -(1 / (2 * (μ : ℂ) * D)) * (2 * (a : ℂ) * Complex.sin w - (μ : ℂ) * Complex.cos w) *
      Complex.exp (2 * (a : ℂ) * z)]
/-- Explicit spacelike ZMC surface model realizing the `C < 0` branch
`ρ(u) = e^{2au} cos(μ u - φ) / μ`. -/
noncomputable def spacelikeNegBranchModel (a μ φ : ℝ) (p : Fin 2 → ℝ) : Fin 3 → ℝ :=
  spacelikeWeierstrassMap (negBranchPrim a μ φ) p
/-- Definitional unfolding of `spacelikeNegBranchModel`. -/
theorem spacelikeNegBranchModel_def (a μ φ : ℝ) (p : Fin 2 → ℝ) :
    spacelikeNegBranchModel a μ φ p =
      spacelikeWeierstrassMap (fun z ↦
        let w : ℂ := (μ : ℂ) * z - (φ : ℂ); let D : ℂ := 4 * (a : ℂ) ^ 2 + (μ : ℂ) ^ 2
        ![-(1 / (4 * (a : ℂ) * (μ : ℂ))) * Complex.exp (2 * (a : ℂ) * z),
          -(Complex.I / (2 * (μ : ℂ) * D)) * (2 * (a : ℂ) * Complex.cos w + (μ : ℂ) * Complex.sin w)
            * Complex.exp (2 * (a : ℂ) * z),
          -(1 / (2 * (μ : ℂ) * D)) * (2 * (a : ℂ) * Complex.sin w - (μ : ℂ) * Complex.cos w) *
            Complex.exp (2 * (a : ℂ) * z)]) p := by
  unfold spacelikeNegBranchModel negBranchPrim; rfl
private lemma ccos_csin_normSq (x y : ℝ) :
    Complex.normSq (Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)) =
        Real.cos x ^ 2 + Real.sinh y ^ 2 ∧
      Complex.normSq (Complex.sin ((x : ℂ) + (y : ℂ) * Complex.I)) =
        Real.sin x ^ 2 + Real.sinh y ^ 2 := by
  have hch := Real.cosh_sq_sub_sinh_sq y; have hcs := Real.cos_sq_add_sin_sq x
  refine ⟨?_, ?_⟩
  · rw [Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination Real.cos x ^ 2 * hch + Real.sinh y ^ 2 * hcs
  · rw [Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination Real.sin x ^ 2 * hch + Real.sinh y ^ 2 * hcs

/-- `spacelikeNegBranchModel a μ φ` satisfies `HasTwistOn` with `ρ(u) = e^{2au} cos(μ u - φ) / μ`,
twist `v ↦ a v`, principal curvatures `± e^{2au} / ρ(u)²`, and `meanCurv = 0`. -/
theorem spacelikeNegBranchModel_hasTwistOn {a μ φ : ℝ} {I J : Set ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (ha : a ≠ 0) (hμ : 0 < μ) (hpos : ∀ u ∈ I, 0 < Real.cos (μ * u - φ)) :
    let g : ℂ → ℂ := fun z ↦
      Complex.sin (((μ : ℂ) * z - (φ : ℂ)) / 2) / Complex.cos (((μ : ℂ) * z - (φ : ℂ)) / 2)
    let ρ : ℝ → ℝ := fun u ↦ Real.exp (2 * a * u) * Real.cos (μ * u - φ) / μ
    HasTwistOn (spacelikeNegBranchModel a μ φ) (spacelikeStereoNormal g)
        I J ρ 1 1 (fun v ↦ a * v)
        (fun u ↦ Real.exp (2 * a * u) / ρ u ^ 2) (fun u ↦ -Real.exp (2 * a * u) / ρ u ^ 2) ∧
      ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign (spacelikeNegBranchModel a μ φ)
        (spacelikeStereoNormal g) p = 0 := by
  intro g ρ
  set f : ℂ → ℂ := fun z ↦ -(1 / (μ : ℂ)) * Complex.cos (((μ : ℂ) * z - (φ : ℂ)) / 2) ^ 2 *
    Complex.exp (2 * (a : ℂ) * z)
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hμC : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hDC : (4 * (a : ℂ) ^ 2 + (μ : ℂ) ^ 2) ≠ 0 := by
    rw [show 4 * (a : ℂ) ^ 2 + (μ : ℂ) ^ 2 = ((4 * a ^ 2 + μ ^ 2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hsplit : ∀ z : ℂ, ((μ : ℂ) * z - (φ : ℂ)) / 2 =
      (((μ * z.re - φ) / 2 : ℝ) : ℂ) + ((μ * z.im / 2 : ℝ) : ℂ) * Complex.I := fun z ↦ by
    apply Complex.ext <;> simp [Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hcos_ne : ∀ z : ℂ, z.re ∈ I → Complex.cos (((μ : ℂ) * z - (φ : ℂ)) / 2) ≠ 0 := by
    intro z hz h0; have hns := congrArg Complex.normSq h0
    rw [hsplit z, (ccos_csin_normSq _ _).1, map_zero] at hns
    have h2 := Real.cos_two_mul ((μ * z.re - φ) / 2)
    rw [show 2 * ((μ * z.re - φ) / 2) = μ * z.re - φ by ring] at h2
    nlinarith [hpos z.re hz, sq_nonneg (Real.sinh (μ * z.im / 2))]
  have hζ_d : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ ((μ : ℂ) * w - (φ : ℂ)) / 2) ((μ : ℂ) / 2) z :=
    fun z ↦ by simpa using (((hasDerivAt_id z).const_mul (μ : ℂ)).sub_const (φ : ℂ)).div_const 2
  have hg_d : ∀ z : ℂ, z.re ∈ I →
      HasDerivAt g ((μ : ℂ) / 2 / Complex.cos (((μ : ℂ) * z - (φ : ℂ)) / 2) ^ 2) z := fun z hz ↦ by
    refine ((hζ_d z).csin.fun_div (hζ_d z).ccos (hcos_ne z hz)).congr_deriv ?_; congr 1
    linear_combination ((μ : ℂ) / 2) * Complex.sin_sq_add_cos_sq (((μ : ℂ) * z - (φ : ℂ)) / 2)
  rw [show spacelikeNegBranchModel a μ φ = spacelikeWeierstrassMap (negBranchPrim a μ φ) from
    funext fun p ↦ spacelikeNegBranchModel_def a μ φ p]
  refine weier_twist_std (f := f) hI hJ
    (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      (Real.contDiff_cos.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).div_const
      μ).contDiffOn
    (fun u hu ↦ div_pos (mul_pos (Real.exp_pos _) (hpos u hu)) hμ)
    (fun z hz ↦ (hg_d z hz.1).differentiableAt.differentiableWithinAt)
    (Differentiable.differentiableOn fun z ↦ ((((hζ_d z).ccos.fun_pow 2).const_mul
      (-(1 / (μ : ℂ)))).fun_mul (hd_cexp (2 * (a : ℂ)) z)).differentiableAt) ?_ ?_ ?_
  · intro z hz k; set w : ℂ := (μ : ℂ) * z - (φ : ℂ); set D : ℂ := 4 * (a : ℂ) ^ 2 + (μ : ℂ) ^ 2
    have hcne : Complex.cos (w / 2) ≠ 0 := hcos_ne z hz.1
    have hw_d : HasDerivAt (fun ζ : ℂ ↦ (μ : ℂ) * ζ - (φ : ℂ)) (μ : ℂ) z := by
      simpa using ((hasDerivAt_id z).const_mul (μ : ℂ)).sub_const (φ : ℂ)
    have he_d := hd_cexp (2 * (a : ℂ)) z
    have hcdbl : Complex.cos w = Complex.cos (w / 2) ^ 2 - Complex.sin (w / 2) ^ 2 := by
      have h := Complex.cos_two_mul' (w / 2); rwa [show 2 * (w / 2) = w by ring] at h
    have hsdbl : Complex.sin w = 2 * Complex.sin (w / 2) * Complex.cos (w / 2) := by
      have h := Complex.sin_two_mul (w / 2); rwa [show 2 * (w / 2) = w by ring] at h
    fin_cases k
    · refine (he_d.const_mul (-(1 / (4 * (a : ℂ) * (μ : ℂ))))).congr_deriv ?_
      simp only [Fin.zero_eta, spacelikeWeierstrassPhi_zero, g, f]
      change -(1 / (4 * (a : ℂ) * (μ : ℂ))) * (2 * (a : ℂ) * Complex.exp (2 * (a : ℂ) * z)) =
        1 / 2 * (1 + (Complex.sin (w / 2) / Complex.cos (w / 2)) ^ 2) *
          (-(1 / (μ : ℂ)) * Complex.cos (w / 2) ^ 2 * Complex.exp (2 * (a : ℂ) * z))
      field_simp [haC, hμC, hcne]; linear_combination (4 : ℂ) * Complex.sin_sq_add_cos_sq (w / 2)
    · have hlin := (hw_d.ccos.const_mul (2 * (a : ℂ))).fun_add (hw_d.csin.const_mul (μ : ℂ))
      refine ((hlin.const_mul (-(Complex.I / (2 * (μ : ℂ) * D)))).fun_mul he_d).congr_deriv ?_
      simp only [Fin.mk_one, spacelikeWeierstrassPhi_one, g, f]
      change -(Complex.I / (2 * (μ : ℂ) * D)) * _ * _ + _ =
        Complex.I / 2 * (1 - (Complex.sin (w / 2) / Complex.cos (w / 2)) ^ 2) *
          (-(1 / (μ : ℂ)) * Complex.cos (w / 2) ^ 2 * Complex.exp (2 * (a : ℂ) * z))
      field_simp [hμC, hDC, hcne]; dsimp only [D]; rw [hcdbl]; ring
    · have hlin := (hw_d.csin.const_mul (2 * (a : ℂ))).fun_sub (hw_d.ccos.const_mul (μ : ℂ))
      refine ((hlin.const_mul (-(1 / (2 * (μ : ℂ) * D)))).fun_mul he_d).congr_deriv ?_
      simp only [Fin.reduceFinMk, spacelikeWeierstrassPhi_two, g, f]
      change -(1 / (2 * (μ : ℂ) * D)) * _ * _ + _ =
        Complex.sin (w / 2) / Complex.cos (w / 2) *
          (-(1 / (μ : ℂ)) * Complex.cos (w / 2) ^ 2 * Complex.exp (2 * (a : ℂ) * z))
      field_simp [hμC, hDC, hcne]; dsimp only [D]; rw [hsdbl]; ring
  · intro u hu v _
    set z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I; set ζ : ℂ := ((μ : ℂ) * z - (φ : ℂ)) / 2
    have hns : 0 < Complex.normSq (Complex.cos ζ) :=
      Complex.normSq_pos.mpr (hcos_ne z (by simpa [z] using hu))
    have hns_d : Complex.normSq (Complex.cos ζ) - Complex.normSq (Complex.sin ζ) =
        Real.cos (μ * u - φ) := by
      have hsp := hsplit z; simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add, z] at hsp
      change Complex.normSq (Complex.cos (((μ : ℂ) * z - (φ : ℂ)) / 2)) -
        Complex.normSq (Complex.sin (((μ : ℂ) * z - (φ : ℂ)) / 2)) = Real.cos (μ * u - φ)
      rw [hsp, (ccos_csin_normSq _ _).1, (ccos_csin_normSq _ _).2]
      have hdbl := Real.cos_two_mul' ((μ * u - φ) / 2)
      rw [show 2 * ((μ * u - φ) / 2) = μ * u - φ by ring] at hdbl; linarith
    have h1g : 1 - Complex.normSq (g z) = Real.cos (μ * u - φ) / Complex.normSq (Complex.cos ζ) :=
      by dsimp only [g]; rw [map_div₀, one_sub_div hns.ne', hns_d]
    have hnf : ‖f z‖ = μ⁻¹ * Complex.normSq (Complex.cos ζ) * Real.exp (2 * a * u) := by
      have hc : 2 * (a : ℂ) * z = ((2 * a : ℝ) : ℂ) * z := by push_cast; ring
      dsimp only [f]; rw [hc, norm_mul, norm_mul, norm_neg, norm_div, norm_one, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hμ, Complex.sq_norm, norm_cexp_r, one_div]
    rw [hnf, h1g, abs_of_pos (div_pos (hpos u hu) hns)]
    dsimp only [ρ]; field_simp [hμ.ne', hns.ne']
  · intro u hu v _ z
    have hcne : Complex.cos (((μ : ℂ) * z - (φ : ℂ)) / 2) ≠ 0 := hcos_ne z (by simpa [z] using hu)
    rw [(hg_d z (by simpa [z] using hu)).deriv]; dsimp only [f]; field_simp [hμC, hcne]

private lemma deriv_cmul_open {I : Set ℝ} (hI : IsOpen I) {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ 2 ρ I) (s : ℝ) :
    (∀ u ∈ I, deriv (fun t ↦ s * ρ t) u = s * deriv ρ u) ∧
      (∀ u ∈ I, deriv (deriv (fun t ↦ s * ρ t)) u = s * deriv (deriv ρ) u) := by
  have h1 : ∀ u ∈ I, deriv (fun t ↦ s * ρ t) u = s * deriv ρ u := fun u hu ↦
    (((hρ.contDiffAt (hI.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt.const_mul s).deriv
  have hρ' : ContDiffOn ℝ 1 (deriv ρ) I := hρ.deriv_of_isOpen hI (by norm_num)
  exact ⟨h1, fun u hu ↦ ((((hρ'.contDiffAt (hI.mem_nhds hu)).differentiableAt
    (by simp)).hasDerivAt.const_mul s).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hI.mem_nhds hu) h1)).deriv⟩

/-- Complete classification of spacelike intrinsic rotational ZMC surfaces with twist `α(v) = a v`
(`a ≠ 0`) and no open set of umbilic points: up to a positive homothety `s > 0` and a Lorentzian
rigid motion `(Q, c₀)` (`Q ∈ O(2, 1)`), every such surface coincides on `rectDomain I J` with
one of the three Theorem 3.6 (`C > 0`) models or the omitted `C = 0` / `C < 0` models. -/
theorem spacelike_zmc_classification_twist_av
    {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ lam1 lam2 : ℝ → ℝ} {a : ℝ}
    (h : HasTwistOn X N I J ρ 1 1 (fun v ↦ a * v) lam1 lam2)
    (ha : a ≠ 0) (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (humb : HasNoOpenUmbilicSet I lam1 lam2) :
    ∃ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ),
      0 < s ∧ IsLorentzOrthogonal Q ∧
      ((∃ A > 0, ∃ B > 0, 2 * a + B ≠ 0 ∧ 2 * a - B ≠ 0 ∧
          (∀ u ∈ I, A ^ 2 * Real.exp (2 * B * u) ≠ 1) ∧
          ∀ p ∈ rectDomain I J, s • X p = Q.mulVec (thm36Case1 A B a p) + c₀) ∨
       (∃ A > 0, (∀ u ∈ I, A ^ 2 * Real.exp (2 * (2 * a) * u) ≠ 1) ∧
          ∀ p ∈ rectDomain I J, s • X p = Q.mulVec (thm36Case2 A a p) + c₀) ∨
       (∃ A > 0, (∀ u ∈ I, A ^ 2 * Real.exp (2 * (-2 * a) * u) ≠ 1) ∧
          ∀ p ∈ rectDomain I J, s • X p = Q.mulVec (thm36Case3 A a p) + c₀) ∨
       (∃ σ₀ : ℝ, σ₀ ^ 2 = 1 ∧ ∃ d₀ : ℝ, (∀ u ∈ I, 0 < σ₀ * u + d₀) ∧
          ∀ p ∈ rectDomain I J, s • X p = Q.mulVec (spacelikeZeroBranchModel a σ₀ d₀ p) + c₀) ∨
       (∃ μ > 0, ∃ φ : ℝ, (∀ u ∈ I, 0 < Real.cos (μ * u - φ)) ∧
          ∀ p ∈ rectDomain I J, s • X p = Q.mulVec (spacelikeNegBranchModel a μ φ p) + c₀)) := by
  have hI := h.isIntrinsicRotational.isOpenInterval_left
  have hJ := h.isIntrinsicRotational.isOpenInterval_right
  obtain ⟨b, hb, hl1, hl2, hode⟩ :=
    corollary_principalCurv_and_conformalODE_of_cmc_linear h humb hH (c := 0) (fun v _ ↦ by ring)
  set s : ℝ := |b|⁻¹; have hs_pos : 0 < s := inv_pos.mpr (abs_pos.mpr hb)
  have hcd : ContDiffOn ℝ 2 (fun u ↦ s * ρ u) I :=
    contDiffOn_const.mul h.isIntrinsicRotational.contDiffOn_rho
  have hX1_mk : ∀ {N₁ : (Fin 2 → ℝ) → Fin 3 → ℝ} {l1 l2 : ℝ → ℝ},
      HasTwistOn (fun p ↦ s • X p) N₁ I J (fun u ↦ s * ρ u) 1 1 (fun v ↦ a * v) l1 l2 →
      (∀ u ∈ I, Real.exp (2 * a * u) / (s * ρ u) ^ 2 = l1 u) →
      (∀ u ∈ I, -Real.exp (2 * a * u) / (s * ρ u) ^ 2 = l2 u) →
      ∃ N' : (Fin 2 → ℝ) → Fin 3 → ℝ, HasTwistOn (fun p ↦ s • X p) N' I J (fun u ↦ s * ρ u)
        1 1 (fun v ↦ a * v) (fun u ↦ Real.exp (2 * a * u) / (s * ρ u) ^ 2)
        (fun u ↦ -Real.exp (2 * a * u) / (s * ρ u) ^ 2) := fun {N₁} _ _ ht h1 h2 ↦
    ⟨N₁, twist_congr ht hcd (fun _ _ ↦ rfl) (contDiff_const.mul contDiff_id) (fun _ _ ↦ rfl) h1 h2⟩
  obtain ⟨N₁, hX1⟩ : ∃ N₁ : (Fin 2 → ℝ) → Fin 3 → ℝ, HasTwistOn (fun p ↦ s • X p) N₁ I J
      (fun u ↦ s * ρ u) 1 1 (fun v ↦ a * v) (fun u ↦ Real.exp (2 * a * u) / (s * ρ u) ^ 2)
      (fun u ↦ -Real.exp (2 * a * u) / (s * ρ u) ^ 2) := by
    rcases lt_or_gt_of_ne hb with hbn | hbp
    · exact hX1_mk (h.neg_normal.homothety hs_pos)
        (fun u hu ↦ by rw [hl1 u hu]; simp only [s, inv_inv, abs_of_neg hbn]
                       field_simp [hb, (h.isIntrinsicRotational.rho_pos hu).ne']; ring)
        (fun u hu ↦ by rw [hl2 u hu]; simp only [s, inv_inv, abs_of_neg hbn]
                       field_simp [hb, (h.isIntrinsicRotational.rho_pos hu).ne']; ring)
    · exact hX1_mk (h.homothety hs_pos)
        (fun u hu ↦ by rw [hl1 u hu]; simp only [s, inv_inv, abs_of_pos hbp]
                       field_simp [hb, (h.isIntrinsicRotational.rho_pos hu).ne']; ring)
        (fun u hu ↦ by rw [hl2 u hu]; simp only [s, inv_inv, abs_of_pos hbp]
                       field_simp [hb, (h.isIntrinsicRotational.rho_pos hu).ne']; ring)
  set ρ₁ : ℝ → ℝ := fun u ↦ s * ρ u
  have hsol : IsConformalFactorODESolOn 1 a ρ₁ I := by
    refine ⟨hcd, fun u hu ↦ mul_pos hs_pos (h.isIntrinsicRotational.rho_pos hu), fun u hu ↦ ?_⟩
    obtain ⟨hd1, hd2⟩ := deriv_cmul_open hI.isOpen h.isIntrinsicRotational.contDiffOn_rho s
    rw [hd1 u hu, hd2 u hu]
    have hs2 : |b|⁻¹ ^ 2 * b ^ 2 = 1 := by
      rw [inv_pow, sq_abs]; exact inv_mul_cancel₀ (pow_ne_zero 2 hb)
    dsimp only [ρ₁, s]; linear_combination |b|⁻¹ ^ 2 * hode u hu - Real.exp (4 * a * u) * hs2
  have hcong_to : ∀ {Y M : (Fin 2 → ℝ) → Fin 3 → ℝ} {ρ' : ℝ → ℝ},
      HasTwistOn Y M I J ρ' 1 1 (fun v ↦ a * v) (fun u ↦ Real.exp (2 * a * u) / ρ' u ^ 2)
        (fun u ↦ -Real.exp (2 * a * u) / ρ' u ^ 2) → (∀ u ∈ I, ρ₁ u = ρ' u) →
      ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ), IsLorentzOrthogonal Q ∧
        ∀ p ∈ rectDomain I J, s • X p = Q.mulVec (Y p) + c₀ := fun hmod hρeq ↦ by
    obtain ⟨Q, c₀, hQ, hc, _⟩ := hasTwistOn_congruence hmod (twist_congr hX1
      hmod.isIntrinsicRotational.contDiffOn_rho (fun u hu ↦ (hρeq u hu).symm)
      (contDiff_const.mul contDiff_id) (fun _ _ ↦ rfl)
      (fun u hu ↦ by rw [← hρeq u hu]) (fun u hu ↦ by rw [← hρeq u hu]))
    exact ⟨Q, c₀, hQ, hc⟩
  have hpos_br : ∀ (A B : ℝ), 0 < A → 0 < B → (∀ u ∈ I, ρ₁ u = |paperConformalFactor 1 a A B u|) →
      ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ), IsLorentzOrthogonal Q ∧
        ((∃ A > 0, ∃ B > 0, 2 * a + B ≠ 0 ∧ 2 * a - B ≠ 0 ∧
            (∀ u ∈ I, A ^ 2 * Real.exp (2 * B * u) ≠ 1) ∧
            ∀ p ∈ rectDomain I J, s • X p = Q.mulVec (thm36Case1 A B a p) + c₀) ∨
         (∃ A > 0, (∀ u ∈ I, A ^ 2 * Real.exp (2 * (2 * a) * u) ≠ 1) ∧
            ∀ p ∈ rectDomain I J, s • X p = Q.mulVec (thm36Case2 A a p) + c₀) ∨
         (∃ A > 0, (∀ u ∈ I, A ^ 2 * Real.exp (2 * (-2 * a) * u) ≠ 1) ∧
            ∀ p ∈ rectDomain I J, s • X p = Q.mulVec (thm36Case3 A a p) + c₀)) := by
    intro A B hA hB hρeq
    have hd : ∀ u ∈ I, A ^ 2 * Real.exp (2 * B * u) ≠ 1 := fun u hu h1 ↦ by
      have h0 : paperConformalFactor 1 a A B u = 0 := by
        rw [pcf_eq_factor a A B u hA.ne', h1, sub_self, mul_zero]
      have hp := hsol.2.1 u hu; rw [hρeq u hu, h0, abs_zero] at hp; exact lt_irrefl 0 hp
    have hsq : ∀ f : ℝ → ℝ, (fun u ↦ Real.exp (2 * a * u) / f u ^ 2) =
        fun u ↦ Real.exp (2 * a * u) / |f u| ^ 2 := fun _ ↦ by ext u; rw [sq_abs]
    have hsqN : ∀ f : ℝ → ℝ, (fun u ↦ -Real.exp (2 * a * u) / f u ^ 2) =
        fun u ↦ -Real.exp (2 * a * u) / |f u| ^ 2 := fun _ ↦ by ext u; rw [sq_abs]
    by_cases hp : 2 * a + B = 0
    · obtain rfl : B = -2 * a := by linarith
      obtain ⟨_, _, hm, _⟩ := thm36Case3_properties hI hJ hA.ne' ha hd; rw [hsq, hsqN] at hm
      obtain ⟨Q, c₀, hQ, hc⟩ := hcong_to hm hρeq; exact ⟨Q, c₀, hQ, Or.inr (Or.inr ⟨A, hA, hd, hc⟩)⟩
    · by_cases hm : 2 * a - B = 0
      · obtain rfl : B = 2 * a := by linarith
        obtain ⟨_, _, hm', _⟩ := thm36Case2_properties hI hJ hA.ne' ha hd; rw [hsq, hsqN] at hm'
        obtain ⟨Q, c₀, hQ, hc⟩ := hcong_to hm' hρeq
        exact ⟨Q, c₀, hQ, Or.inr (Or.inl ⟨A, hA, hd, hc⟩)⟩
      · obtain ⟨_, _, hm', _⟩ := thm36Case1_properties hI hJ hA.ne' hB.ne' ha hp hm hd
        rw [hsq, hsqN] at hm'; obtain ⟨Q, c₀, hQ, hc⟩ := hcong_to hm' hρeq
        exact ⟨Q, c₀, hQ, Or.inl ⟨A, hA, B, hB, hp, hm, hd, hc⟩⟩
  rcases hI.conformalFactorODE_pos_classification hsol with
    ⟨A, hA, B, hB, hrep⟩ | ⟨A, hA, B, hB, hrep⟩ | ⟨σ₀, hσ, d₀, hrep⟩ | ⟨μ, hμ, c₁, c₂, hsq, hrep⟩
  · obtain ⟨Q, c₀, hQ, h1 | h2 | h3⟩ := hpos_br A B hA hB fun u hu ↦ by
      rw [hrep u hu, abs_of_pos (by rw [← hrep u hu]; exact hsol.2.1 u hu)]
    exacts [⟨s, Q, c₀, hs_pos, hQ, Or.inl h1⟩, ⟨s, Q, c₀, hs_pos, hQ, Or.inr (Or.inl h2)⟩,
      ⟨s, Q, c₀, hs_pos, hQ, Or.inr (Or.inr (Or.inl h3))⟩]
  · obtain ⟨Q, c₀, hQ, h1 | h2 | h3⟩ := hpos_br A B hA hB fun u hu ↦ by
      rw [show paperConformalFactor 1 a A B u = -ρ₁ u by
        rw [hrep u hu, paperConformalFactor_def]; ring, abs_neg, abs_of_pos (hsol.2.1 u hu)]
    exacts [⟨s, Q, c₀, hs_pos, hQ, Or.inl h1⟩, ⟨s, Q, c₀, hs_pos, hQ, Or.inr (Or.inl h2)⟩,
      ⟨s, Q, c₀, hs_pos, hQ, Or.inr (Or.inr (Or.inl h3))⟩]
  · have hpos_l : ∀ u ∈ I, 0 < σ₀ * u + d₀ := fun u hu ↦
      pos_of_mul_pos_right (by rw [← hrep u hu]; exact hsol.2.1 u hu) (Real.exp_pos _).le
    obtain ⟨hm, _⟩ := spacelikeZeroBranchModel_hasTwistOn hI hJ ha hσ hpos_l
    obtain ⟨Q, c₀, hQ, hc⟩ := hcong_to hm hrep
    exact ⟨s, Q, c₀, hs_pos, hQ, Or.inr (Or.inr (Or.inr (Or.inl ⟨σ₀, hσ, d₀, hpos_l, hc⟩)))⟩
  · set z : ℂ := ⟨μ * c₁, μ * c₂⟩
    have hns : Complex.normSq z = 1 := by
      rw [Complex.normSq_apply]; change (μ * c₁) * (μ * c₁) + (μ * c₂) * (μ * c₂) = 1
      rw [show (μ * c₁) * (μ * c₁) + (μ * c₂) * (μ * c₂) = μ ^ 2 * (c₁ ^ 2 + c₂ ^ 2) by ring,
        hsq, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hμ.ne')]
    have hnorm : ‖z‖ = 1 := by nlinarith [Complex.sq_norm z, hns, norm_nonneg z]
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hnorm; norm_num at hnorm
    have hφ : ∀ u : ℝ, c₁ * Real.cos (μ * u) + c₂ * Real.sin (μ * u) =
        Real.cos (μ * u - Complex.arg z) / μ := fun u ↦ by
      rw [Real.cos_sub, Complex.cos_arg hz0, Complex.sin_arg, hnorm, div_one, div_one]
      change c₁ * Real.cos (μ * u) + c₂ * Real.sin (μ * u) =
        (Real.cos (μ * u) * (μ * c₁) + Real.sin (μ * u) * (μ * c₂)) / μ; field_simp [hμ.ne']
    have hrep' : ∀ u ∈ I, ρ₁ u = Real.exp (2 * a * u) * Real.cos (μ * u - Complex.arg z) / μ :=
      fun u hu ↦ by rw [hrep u hu, hφ u]; ring
    have hpos_c : ∀ u ∈ I, 0 < Real.cos (μ * u - Complex.arg z) := fun u hu ↦
      pos_of_mul_pos_right ((div_pos_iff_of_pos_right hμ).mp
        (by rw [← hrep' u hu]; exact hsol.2.1 u hu)) (Real.exp_pos _).le
    obtain ⟨hm, _⟩ := spacelikeNegBranchModel_hasTwistOn hI hJ ha hμ hpos_c
    obtain ⟨Q, c₀, hQ, hc⟩ := hcong_to hm hrep'
    exact ⟨s, Q, c₀, hs_pos, hQ,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨μ, hμ, Complex.arg z, hpos_c, hc⟩)))⟩

/-- End-to-end spacelike ZMC classification from Theorem 1.4: any spacelike ZMC
intrinsic rotational surface `(X, N)` with non-constant twist `α` (never a constant multiple of
`π / 2` on an open subinterval) and no open set of umbilic points has linear twist `a v + c`
(`a ≠ 0`), and its zero-shift associate `Y = associateSpacelike X Xstar (-2 * c)` recovers `X`
and is homothetic and Lorentz-congruent to one of the five explicit spacelike ZMC models. -/
theorem spacelike_zmc_classification_from_tmain
    {X N : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {ρ α lam1 lam2 : ℝ → ℝ}
    (h : HasTwistOn X N I J ρ 1 1 α lam1 lam2)
    (hH : ∀ p ∈ rectDomain I J, meanCurv minkowski3Sign X N p = 0)
    (humb : HasNoOpenUmbilicSet I lam1 lam2)
    (hα_nonconst : ∃ v₁ ∈ J, ∃ v₂ ∈ J, α v₁ ≠ α v₂)
    (hα_spacelike : ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ J →
      ∀ k : ℤ, ¬(∀ v ∈ V, α v = k * (Real.pi / 2))) :
    ∃ (a c : ℝ) (Xstar Ystar : (Fin 2 → ℝ) → Fin 3 → ℝ)
      (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ),
      let Y := associateSpacelike X Xstar (-2 * c)
      a ≠ 0 ∧ (∀ v ∈ J, α v = a * v + c) ∧
      ContDiffOn ℝ 3 Xstar (rectDomain I J) ∧
      (∀ p ∈ rectDomain I J, coordPartial 0 Xstar p = coordPartial 1 X p ∧
        coordPartial 1 Xstar p = -coordPartial 0 X p) ∧
      ContDiffOn ℝ 3 Ystar (rectDomain I J) ∧
      (∀ p ∈ rectDomain I J, coordPartial 0 Ystar p = coordPartial 1 Y p ∧
        coordPartial 1 Ystar p = -coordPartial 0 Y p) ∧
      X = associateSpacelike Y Ystar (2 * c) ∧ 0 < s ∧ IsLorentzOrthogonal Q ∧
      ((∃ A > 0, ∃ B > 0, 2 * a + B ≠ 0 ∧ 2 * a - B ≠ 0 ∧
          (∀ u ∈ I, A ^ 2 * Real.exp (2 * B * u) ≠ 1) ∧
          ∀ p ∈ rectDomain I J, s • Y p = Q.mulVec (thm36Case1 A B a p) + c₀) ∨
       (∃ A > 0, (∀ u ∈ I, A ^ 2 * Real.exp (2 * (2 * a) * u) ≠ 1) ∧
          ∀ p ∈ rectDomain I J, s • Y p = Q.mulVec (thm36Case2 A a p) + c₀) ∨
       (∃ A > 0, (∀ u ∈ I, A ^ 2 * Real.exp (2 * (-2 * a) * u) ≠ 1) ∧
          ∀ p ∈ rectDomain I J, s • Y p = Q.mulVec (thm36Case3 A a p) + c₀) ∨
       (∃ σ₀ : ℝ, σ₀ ^ 2 = 1 ∧ ∃ d₀ : ℝ, (∀ u ∈ I, 0 < σ₀ * u + d₀) ∧
          ∀ p ∈ rectDomain I J, s • Y p = Q.mulVec (spacelikeZeroBranchModel a σ₀ d₀ p) + c₀) ∨
       (∃ μ > 0, ∃ φ : ℝ, (∀ u ∈ I, 0 < Real.cos (μ * u - φ)) ∧
          ∀ p ∈ rectDomain I J, s • Y p = Q.mulVec (spacelikeNegBranchModel a μ φ p) + c₀)) := by
  have hα_nz : ∃ v ∈ J, α v ≠ 0 := by
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := hα_nonconst
    exact if h1 : α v₁ = 0 then ⟨v₂, hv₂, fun h2 ↦ hne (h1.trans h2.symm)⟩ else ⟨v₁, hv₁, h1⟩
  obtain ⟨_, ⟨a, c, hα⟩⟩ := main_twist_cmc_and_linear h humb hα_nz (fun _ ↦ hα_spacelike)
  have ha : a ≠ 0 := fun ha0 ↦ by
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := hα_nonconst
    exact hne (by rw [hα v₁ hv₁, hα v₂ hv₂, ha0]; ring)
  obtain ⟨Xstar, Ystar, hXs, hXcr, hYtwist, hYH, hYs, hYcr, hrec⟩ :=
    exists_associateSpacelike_zero_shift (twist_congr h h.isIntrinsicRotational.contDiffOn_rho
      (fun _ _ ↦ rfl) ((contDiff_const.mul contDiff_id).add contDiff_const)
      (fun v hv ↦ (hα v hv).symm) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)) hH
  obtain ⟨s, Q, c₀, hs, hQ, hclass⟩ := spacelike_zmc_classification_twist_av hYtwist ha hYH humb
  exact ⟨a, c, Xstar, Ystar, s, Q, c₀, ha, hα, hXs, hXcr, hYs, hYcr, hrec, hs, hQ, hclass⟩

private lemma not_homothetic_t36_of_d2_le {X : (Fin 2 → ℝ) → Fin 3 → ℝ} {I J : Set ℝ} {y : ℝ → ℝ}
    (hI : IsOpenInterval I) (hJ : IsOpenInterval J)
    (hX_ff : ∀ p ∈ rectDomain I J, firstFundForm minkowski3Sign X p =
        (Real.exp (2 * p 0) * y (p 0)) ^ 2 • Matrix.diagonal ![1, 1])
    (hy_pos : ∀ u ∈ I, 0 < y u) (u₀ : ℝ) (hu₀ : u₀ ∈ I) (hy_d2 : deriv (deriv y) u₀ ≤ 0) :
    ∀ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ),
      0 < s → IsLorentzOrthogonal Q →
      (∀ (A B : ℝ), A ≠ 0 → B ≠ 0 → 2 + B ≠ 0 → 2 - B ≠ 0 →
        ¬(∀ p ∈ rectDomain I J, s • X p = Q.mulVec (thm36Case1 A B 1 p) + c₀)) ∧
      (∀ (A : ℝ), A ≠ 0 → ¬(∀ p ∈ rectDomain I J, s • X p = Q.mulVec (thm36Case2 A 1 p) + c₀)) ∧
      (∀ (A : ℝ), A ≠ 0 → ¬(∀ p ∈ rectDomain I J, s • X p = Q.mulVec (thm36Case3 A 1 p) + c₀)) := by
  have hcore : ∀ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ) (F : ℂ → Fin 3 → ℂ)
      (A B : ℝ), 0 < s → IsLorentzOrthogonal Q → A ≠ 0 → B ≠ 0 →
      (∀ z k, HasDerivAt (fun w ↦ F w k) (spacelikeWeierstrassPhi (t36G A B) (t36F A B 1) z k) z) →
      ¬(∀ p ∈ rectDomain I J, s • X p = Q.mulVec (spacelikeWeierstrassMap F p) + c₀) := by
    intro s Q c₀ F A B hs hQ hA hB hF hcong
    obtain ⟨v₀, hv₀⟩ := hJ.nonempty; have hU := isOpen_rectDomain hI.isOpen hJ.isOpen
    have hYcd : ContDiff ℝ 2 (spacelikeWeierstrassMap F) := contDiff_pi.mpr fun k ↦ by
      rw [show (fun x ↦ spacelikeWeierstrassMap F x k) =
        fun x ↦ 2 * Complex.reCLM ((fun w ↦ F w k) ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)) from
        funext fun x ↦ spacelikeWeierstrassMap_apply F x k]
      exact contDiff_const.mul (Complex.reCLM.contDiff.comp (((contDiffOn_univ.mp
        ((Differentiable.differentiableOn fun w ↦ (hF w k).differentiableAt).contDiffOn
          isOpen_univ)).restrict_scalars ℝ).comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_fin2_proj 0)).add
          ((Complex.ofRealCLM.contDiff.comp (contDiff_fin2_proj 1)).mul contDiff_const))))
    have hff_eq : ∀ u ∈ I, paperConformalFactor 1 1 A B u ^ 2 =
        (s * (Real.exp (2 * u) * y u)) ^ 2 := fun u hu ↦ by
      have hp : uvVec u v₀ ∈ rectDomain I J := by simp [hu, hv₀]
      have hev := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) hcong
      have hffL : firstFundForm minkowski3Sign (fun q ↦ s • X q) (uvVec u v₀) =
          firstFundForm minkowski3Sign (fun q ↦ Q.mulVec (spacelikeWeierstrassMap F q) + c₀)
            (uvVec u v₀) := by
        ext i j; rw [firstFundForm_apply, firstFundForm_apply,
          coordPartial_congr_of_nhds hev, coordPartial_congr_of_nhds hev]
      have hYff : firstFundForm minkowski3Sign (spacelikeWeierstrassMap F) (uvVec u v₀) =
          paperConformalFactor 1 1 A B u ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        rw [(spacelikeWeierstrassMap_wirtinger_and_firstFundForm (g := t36G A B) (f := t36F A B 1)
          (hF ((u : ℂ) + (v₀ : ℂ) * Complex.I)) rfl).2.2.2.1]; congr 1
        simp only [uvVec_zero, uvVec_one]
        rw [← Complex.sq_norm, ← sq_abs (1 - _), ← mul_pow, (t36_weier_data (a := 1) hA hB).2.1,
          sq_abs]
      rw [(homothety_invariants hs.ne' (uvVec u v₀) (X := X) (N := fun _ ↦ 0)).1,
        (rigidMotion_invariants hQ c₀ hU hYcd.contDiffOn hp (N := fun _ ↦ 0)).1,
        hX_ff _ hp, hYff] at hffL
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hffL
      simp only [uvVec_zero, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        Matrix.cons_val_zero, smul_eq_mul, mul_one] at h00
      linarith [show s ^ 2 * (Real.exp (2 * u) * y u) ^ 2 = (s * (Real.exp (2 * u) * y u)) ^ 2
        by ring]
    set y₀ : ℝ → ℝ := fun u ↦ (-A * Real.exp (B * u) + A⁻¹ * Real.exp (-B * u)) / (2 * B)
    have hpy : ∀ u, paperConformalFactor 1 1 A B u = Real.exp (2 * u) * y₀ u := fun u ↦ by
      rw [paperConformalFactor_def]; dsimp only [y₀]; ring
    have hy₀_ne : ∀ u ∈ I, y₀ u ≠ 0 := fun u hu h0 ↦ by
      have h1 := hff_eq u hu; rw [hpy u, h0, mul_zero, zero_pow two_ne_zero] at h1
      exact (pow_ne_zero 2 (mul_pos hs (mul_pos (Real.exp_pos _) (hy_pos u hu))).ne') h1.symm
    have hy₀_cd : ContDiff ℝ ∞ y₀ :=
      ((contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).add
        (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))).div_const _
    have hy₀_d2 : deriv (deriv y₀) u₀ = B ^ 2 * y₀ u₀ := by
      rw [show deriv y₀ = fun u ↦ (-A * Real.exp (B * u) - A⁻¹ * Real.exp (-B * u)) / 2 from
        funext fun u ↦ (((((hd_rexp B u).const_mul (-A)).fun_add
          ((hd_rexp (-B) u).const_mul A⁻¹)).div_const (2 * B)).congr_deriv
          (by field_simp [hB]; ring)).deriv]
      refine ((((hd_rexp B u₀).const_mul (-A)).fun_sub
        ((hd_rexp (-B) u₀).const_mul A⁻¹)).div_const 2).deriv.trans ?_
      dsimp only [y₀]; field_simp [hB]; ring
    have hy_sq : ∀ u ∈ I, y₀ u ^ 2 = (s * y u) ^ 2 := fun u hu ↦ by
      have h1 := hff_eq u hu
      rw [hpy u, mul_pow, show (s * (Real.exp (2 * u) * y u)) ^ 2 =
        Real.exp (2 * u) ^ 2 * (s * y u) ^ 2 by ring] at h1
      exact mul_left_cancel₀ (pow_ne_zero 2 (Real.exp_pos _).ne') h1
    obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ u ∈ I, y u = c * y₀ u := by
      rcases sign_const_I hI hy₀_cd.continuous.continuousOn hy₀_ne with hpos | hneg
      · exact ⟨s⁻¹, fun u hu ↦ by
          rw [(sq_eq_sq₀ (hpos u hu).le (mul_pos hs (hy_pos u hu)).le).mp (hy_sq u hu),
            inv_mul_cancel_left₀ hs.ne']⟩
      · exact ⟨-s⁻¹, fun u hu ↦ by
          have h1 := (sq_eq_sq₀ (neg_pos.mpr (hneg u hu)).le
            (mul_pos hs (hy_pos u hu)).le).mp (by rw [neg_sq]; exact hy_sq u hu)
          rw [show y₀ u = -(s * y u) by linarith]; field_simp [hs.ne']⟩
    have hev : y =ᶠ[nhds u₀] fun u ↦ c * y₀ u :=
      Filter.eventuallyEq_of_mem (hI.isOpen.mem_nhds hu₀) hc
    have h2 : deriv (deriv y) u₀ = B ^ 2 * y u₀ := by
      rw [hev.deriv.deriv_eq, (deriv_cmul_open hI.isOpen (hy₀_cd.of_le (by simp)).contDiffOn c).2
        u₀ hu₀, hy₀_d2, hc u₀ hu₀]; ring
    linarith [mul_pos (sq_pos_of_ne_zero hB) (hy_pos u₀ hu₀)]
  intro s Q c₀ hs hQ
  refine ⟨fun A B hA hB hp hm ↦ ?_, fun A hA ↦ ?_, fun A hA ↦ ?_⟩
  · have hp' : 2 * (1 : ℝ) + B ≠ 0 := by simpa using hp
    have hm' : 2 * (1 : ℝ) - B ≠ 0 := by simpa using hm
    rw [t36C1_eq hA hB one_ne_zero hp' hm']
    exact hcore s Q c₀ _ A B hs hQ hA hB (fun z k ↦ t36P1_hd hA hB one_ne_zero hp' hm' z k)
  · rw [t36C2_eq hA one_ne_zero]
    exact hcore s Q c₀ _ A (2 * 1) hs hQ hA (by norm_num) (fun z k ↦ t36P2_hd hA one_ne_zero z k)
  · rw [t36C3_eq hA one_ne_zero]
    exact hcore s Q c₀ _ A (-2 * 1) hs hQ hA (by norm_num) (fun z k ↦ t36P3_hd hA one_ne_zero z k)

/-- Verified erratum counterexample to Theorem 3.6: for `a = 1`, both
`spacelikeZeroBranchModel 1 1 0` on `(0, ∞) × ℝ` (`ρ(u) = u e^{2u}`) and
`spacelikeNegBranchModel 1 1 0` on `(-π/2, π/2) × ℝ` (`ρ(u) = e^{2u} cos u`) satisfy all
hypotheses of Theorem 3.6, yet neither is homothetic and Lorentz-congruent (for any `s > 0`,
`Q ∈ O(2, 1)`, `c₀ ∈ ℝ³`) to any Theorem 3.6 surface for any `A ≠ 0`, `B ≠ 0`. -/
theorem thm36_omitted_branches_counterexample :
    let gZero : ℂ → ℂ := fun z ↦ (1 - z) / (1 + z)
    let ρZero : ℝ → ℝ := fun u ↦ Real.exp (2 * u) * u
    let gNeg : ℂ → ℂ := fun z ↦ Complex.sin (z / 2) / Complex.cos (z / 2)
    let ρNeg : ℝ → ℝ := fun u ↦ Real.exp (2 * u) * Real.cos u
    HasTwistOn (spacelikeZeroBranchModel 1 1 0) (spacelikeStereoNormal gZero)
        (Set.Ioi 0) Set.univ ρZero 1 1 (fun v ↦ v)
        (fun u ↦ Real.exp (2 * u) / ρZero u ^ 2) (fun u ↦ -Real.exp (2 * u) / ρZero u ^ 2) ∧
      (∀ p ∈ rectDomain (Set.Ioi 0) Set.univ, meanCurv minkowski3Sign
        (spacelikeZeroBranchModel 1 1 0) (spacelikeStereoNormal gZero) p = 0) ∧
      HasNoOpenUmbilicSet (Set.Ioi 0)
        (fun u ↦ Real.exp (2 * u) / ρZero u ^ 2) (fun u ↦ -Real.exp (2 * u) / ρZero u ^ 2) ∧
      (∀ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ),
        0 < s → IsLorentzOrthogonal Q →
        (∀ (A B : ℝ), A ≠ 0 → B ≠ 0 → 2 + B ≠ 0 → 2 - B ≠ 0 →
          ¬(∀ p ∈ rectDomain (Set.Ioi 0) Set.univ,
            s • spacelikeZeroBranchModel 1 1 0 p = Q.mulVec (thm36Case1 A B 1 p) + c₀)) ∧
        (∀ (A : ℝ), A ≠ 0 → ¬(∀ p ∈ rectDomain (Set.Ioi 0) Set.univ,
            s • spacelikeZeroBranchModel 1 1 0 p = Q.mulVec (thm36Case2 A 1 p) + c₀)) ∧
        (∀ (A : ℝ), A ≠ 0 → ¬(∀ p ∈ rectDomain (Set.Ioi 0) Set.univ,
            s • spacelikeZeroBranchModel 1 1 0 p = Q.mulVec (thm36Case3 A 1 p) + c₀))) ∧
      HasTwistOn (spacelikeNegBranchModel 1 1 0) (spacelikeStereoNormal gNeg)
        (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) Set.univ ρNeg 1 1 (fun v ↦ v)
        (fun u ↦ Real.exp (2 * u) / ρNeg u ^ 2) (fun u ↦ -Real.exp (2 * u) / ρNeg u ^ 2) ∧
      (∀ p ∈ rectDomain (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) Set.univ, meanCurv minkowski3Sign
        (spacelikeNegBranchModel 1 1 0) (spacelikeStereoNormal gNeg) p = 0) ∧
      HasNoOpenUmbilicSet (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
        (fun u ↦ Real.exp (2 * u) / ρNeg u ^ 2) (fun u ↦ -Real.exp (2 * u) / ρNeg u ^ 2) ∧
      (∀ (s : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (c₀ : Fin 3 → ℝ),
        0 < s → IsLorentzOrthogonal Q →
        (∀ (A B : ℝ), A ≠ 0 → B ≠ 0 → 2 + B ≠ 0 → 2 - B ≠ 0 →
          ¬(∀ p ∈ rectDomain (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) Set.univ,
            s • spacelikeNegBranchModel 1 1 0 p = Q.mulVec (thm36Case1 A B 1 p) + c₀)) ∧
        (∀ (A : ℝ), A ≠ 0 → ¬(∀ p ∈ rectDomain (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) Set.univ,
            s • spacelikeNegBranchModel 1 1 0 p = Q.mulVec (thm36Case2 A 1 p) + c₀)) ∧
        (∀ (A : ℝ), A ≠ 0 → ¬(∀ p ∈ rectDomain (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) Set.univ,
            s • spacelikeNegBranchModel 1 1 0 p = Q.mulVec (thm36Case3 A 1 p) + c₀))) := by
  intro gZero ρZero gNeg ρNeg
  have hZero := spacelikeZeroBranchModel_hasTwistOn (a := 1) (s := 1) (c₀ := 0)
    (isOpenInterval_Ioi 0) isOpenInterval_univ one_ne_zero (by norm_num)
    (fun u hu ↦ by simpa using Set.mem_Ioi.mp hu)
  have hIcos : IsOpenInterval (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    isOpenInterval_Ioo (by linarith [Real.pi_pos])
  have hNeg := spacelikeNegBranchModel_hasTwistOn (a := 1) (μ := 1) (φ := 0)
    hIcos isOpenInterval_univ one_ne_zero zero_lt_one
    (fun u hu ↦ by simpa using Real.cos_pos_of_mem_Ioo hu)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_mul, mul_one, add_zero, sub_zero,
    div_one] at hZero hNeg
  have humb : ∀ (I : Set ℝ) (ρ : ℝ → ℝ), (∀ u ∈ I, 0 < ρ u) → HasNoOpenUmbilicSet I
      (fun u ↦ Real.exp (2 * u) / ρ u ^ 2) (fun u ↦ -Real.exp (2 * u) / ρ u ^ 2) :=
    fun I ρ hρpos ↦ by
      rw [hasNoOpenUmbilicSet_iff]; intro U _ ⟨u, huU⟩ hUI; refine ⟨u, huU, ?_⟩
      have hpos := div_pos (Real.exp_pos (2 * u)) (sq_pos_of_pos (hρpos u (hUI huU)))
      linarith [neg_div (ρ u ^ 2) (Real.exp (2 * u))]
  have hd2_id : deriv (deriv (id : ℝ → ℝ)) 1 ≤ 0 := by
    rw [show deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from funext fun x ↦ (hasDerivAt_id x).deriv,
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)).deriv]
  have hd2_cos : deriv (deriv Real.cos) 0 ≤ 0 := by
    rw [show deriv Real.cos = fun x ↦ -Real.sin x from funext fun x ↦ (Real.hasDerivAt_cos x).deriv,
      (Real.hasDerivAt_sin 0).fun_neg.deriv, Real.cos_zero]; norm_num
  refine ⟨hZero.1, hZero.2, humb _ ρZero (fun u hu ↦ mul_pos (Real.exp_pos _) hu),
    not_homothetic_t36_of_d2_le (isOpenInterval_Ioi 0) isOpenInterval_univ (y := id)
      (fun p hp ↦ hZero.1.isIntrinsicRotational.firstFundForm_eq hp) (fun _ hu ↦ hu) 1 (by norm_num)
      hd2_id,
    hNeg.1, hNeg.2, humb _ ρNeg (fun u hu ↦ mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hu)),
    not_homothetic_t36_of_d2_le hIcos isOpenInterval_univ (y := Real.cos)
      (fun p hp ↦ hNeg.1.isIntrinsicRotational.firstFundForm_eq hp)
      (fun _ hu ↦ Real.cos_pos_of_mem_Ioo hu) 0 ⟨by linarith [Real.pi_pos], by positivity⟩ hd2_cos⟩
end OmittedBranchesAndClassification
end Papers.arxiv_2411_19499
