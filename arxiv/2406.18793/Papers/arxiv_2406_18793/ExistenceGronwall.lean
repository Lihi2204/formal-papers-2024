module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ImplicitGronwall
public import Papers.arxiv_2406_18793.RotheStep

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Initial Velocity, Discrete Grönwall Bounds, and Weighted Agmon Estimates (`arXiv:2406.18793`)

Initial time-derivative compatibility operator `rotheInitVel`, uniform-grid finite-difference bounds
for `C²` reparametrized coefficients, implicit discrete Grönwall exponential estimates, and
weighted `L²` Cauchy–Schwarz, integration-by-parts, and Agmon inequalities, verified under standard
Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open Filter MeasureTheory Set Topology intervalIntegral

section InitVelocity

/-- Initial velocity `V₀ = ∂_s w(·, 0)` determined by the reparametrized PDE at `s = 0`. -/
noncomputable def rotheInitVel (α β : ℝ → ℝ) (γ χ : ℝ) (u₀ : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.I * (Complex.I * (χ : ℂ) * iteratedDeriv 3 u₀ x +
    ((γ * (β 0 - α 0) : ℝ) : ℂ) * iteratedDeriv 2 u₀ x +
    Complex.I * (((β 0 - α 0) ^ 3 * coeffL α β x 0 : ℝ) : ℂ) * deriv u₀ x -
    (((β 0 - α 0) ^ 3 : ℝ) : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x)

theorem rotheInitVel_def (α β : ℝ → ℝ) (γ χ : ℝ) (u₀ : ℝ → ℂ) (x : ℝ) :
    rotheInitVel α β γ χ u₀ x =
      Complex.I * (Complex.I * (χ : ℂ) * iteratedDeriv 3 u₀ x +
        ((γ * (β 0 - α 0) : ℝ) : ℂ) * iteratedDeriv 2 u₀ x +
        Complex.I * (((β 0 - α 0) ^ 3 * coeffL α β x 0 : ℝ) : ℂ) * deriv u₀ x -
        (((β 0 - α 0) ^ 3 : ℝ) : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x) := by rfl

@[simp, grind =] theorem rotheInitVel_apply (α β : ℝ → ℝ) (γ χ : ℝ) (u₀ : ℝ → ℂ) (x : ℝ) :
    rotheInitVel α β γ χ u₀ x =
      Complex.I * (Complex.I * (χ : ℂ) * iteratedDeriv 3 u₀ x +
        ((γ * (β 0 - α 0) : ℝ) : ℂ) * iteratedDeriv 2 u₀ x +
        Complex.I * (((β 0 - α 0) ^ 3 * coeffL α β x 0 : ℝ) : ℂ) * deriv u₀ x -
        (((β 0 - α 0) ^ 3 : ℝ) : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x) := by rfl

theorem contDiff_iteratedDeriv_of_add {n m : ℕ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ (n + m : ℕ) f) : ContDiff ℝ m (iteratedDeriv n f) := by
  induction n generalizing m with
  | zero => simpa using hf
  | succ n ih =>
    have hf' : ContDiff ℝ ((n : WithTop ℕ∞) + ((m + 1 : ℕ) : WithTop ℕ∞)) f := by
      convert hf using 2; norm_cast; omega
    have hm : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (iteratedDeriv n f) := ih hf'
    rw [iteratedDeriv_succ]
    exact (hm : ContDiff ℝ ((m : WithTop ℕ∞) + 1) (iteratedDeriv n f)).deriv'

private lemma contDiff_norm_sq_complex {k : WithTop ℕ∞} {f : ℝ → ℂ} (hf : ContDiff ℝ k f) :
    ContDiff ℝ k (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) := by
  have hre : ContDiff ℝ k (fun x ↦ (f x).re) := Complex.reCLM.contDiff.comp hf
  have him : ContDiff ℝ k (fun x ↦ (f x).im) := Complex.imCLM.contDiff.comp hf
  have hsq : ContDiff ℝ k (fun x ↦ (f x).re ^ 2 + (f x).im ^ 2) := (hre.pow 2).add (him.pow 2)
  have heq : (fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ)) =
      fun x ↦ Complex.ofRealCLM ((f x).re ^ 2 + (f x).im ^ 2) := by
    ext x; simp [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp hsq

theorem contDiff_rotheInitVel {α β : ℝ → ℝ} {γ χ : ℝ} {u₀ : ℝ → ℂ}
    (hu₀ : ContDiff ℝ 6 u₀) : ContDiff ℝ 3 (rotheInitVel α β γ χ u₀) := by
  have h1 : ContDiff ℝ 3 (deriv u₀) := by
    simpa only [iteratedDeriv_one] using
      (contDiff_iteratedDeriv_of_add (n := 1) (m := 5) hu₀).of_le (by norm_num)
  have h2 : ContDiff ℝ 3 (iteratedDeriv 2 u₀) :=
    (contDiff_iteratedDeriv_of_add (n := 2) (m := 4) hu₀).of_le (by norm_num)
  have h3 : ContDiff ℝ 3 (iteratedDeriv 3 u₀) :=
    contDiff_iteratedDeriv_of_add (n := 3) (m := 3) hu₀
  have hu3 : ContDiff ℝ 3 u₀ := hu₀.of_le (by norm_num)
  have hL : ContDiff ℝ 3 (fun x ↦ (((β 0 - α 0) ^ 3 * coeffL α β x 0 : ℝ) : ℂ)) := by
    have heq : (fun x ↦ (((β 0 - α 0) ^ 3 * coeffL α β x 0 : ℝ) : ℂ)) =
        fun x ↦ Complex.ofRealCLM ((β 0 - α 0) ^ 3 * (-deriv α 0 * widthInv α β 0) -
          (β 0 - α 0) ^ 3 * ((deriv β 0 - deriv α 0) * widthInv α β 0) * x) := by
      ext x; simp [coeffL_apply]; ring
    rw [heq]
    exact (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))).of_le le_top
  have hns : ContDiff ℝ 3 (fun x ↦ ((‖u₀ x‖ ^ 2 : ℝ) : ℂ)) := contDiff_norm_sq_complex hu3
  have heq : rotheInitVel α β γ χ u₀ = fun x ↦ Complex.I *
      (Complex.I * (χ : ℂ) * iteratedDeriv 3 u₀ x +
        ((γ * (β 0 - α 0) : ℝ) : ℂ) * iteratedDeriv 2 u₀ x +
        Complex.I * (((β 0 - α 0) ^ 3 * coeffL α β x 0 : ℝ) : ℂ) * deriv u₀ x -
        (((β 0 - α 0) ^ 3 : ℝ) : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x) := by
    ext x; simp [rotheInitVel_apply]
  rw [heq]
  exact contDiff_const.mul ((((contDiff_const.mul h3).add (contDiff_const.mul h2)).add
    ((contDiff_const.mul hL).mul h1)).sub ((contDiff_const.mul hns).mul hu3))

theorem contDiffOn_rotheInitVel {α β : ℝ → ℝ} {γ χ : ℝ} {u₀ : ℝ → ℂ} {s : Set ℝ}
    (hu₀ : ContDiff ℝ 6 u₀) : ContDiffOn ℝ 3 (rotheInitVel α β γ χ u₀) s :=
  (contDiff_rotheInitVel hu₀).contDiffOn

theorem rotheInitVel_pde {α₀ β₀ γ χ T : ℝ} {α β : ℝ → ℝ} (hT : 0 ≤ T)
    (hw : IsBoundedMovingWidth α β α₀ β₀) (hα : ContDiff ℝ 3 α) (hβ : ContDiff ℝ 3 β)
    (u₀ : ℝ → ℂ) (x : ℝ) :
    Complex.I * rotheInitVel α β γ χ u₀ x + Complex.I * (χ : ℂ) * iteratedDeriv 3 u₀ x +
      (reparamGamma α β γ T 0 : ℂ) * iteratedDeriv 2 u₀ x +
      Complex.I * (reparamL α β T x 0 : ℂ) * deriv u₀ x -
      (reparamEta α β T 0 : ℂ) * ((‖u₀ x‖ ^ 2 : ℝ) : ℂ) * u₀ x = 0 := by
  have h0 := invReparamTime_zero hT hw hα hβ
  simp only [rotheInitVel_apply, reparamGamma_apply, reparamL_apply, reparamEta_apply, h0]
  rw [← mul_assoc, Complex.I_mul_I]; ring

end InitVelocity

section GridAndGronwall

/-- Clamped uniform time grid point `min (k * (S / N)) S` in `[0, S]`. -/
noncomputable def gridTime (S : ℝ) (N k : ℕ) : ℝ := min ((k : ℝ) * (S / N)) S

theorem gridTime_def (S : ℝ) (N k : ℕ) : gridTime S N k = min ((k : ℝ) * (S / N)) S := by rfl

@[simp, grind =] theorem gridTime_apply (S : ℝ) (N k : ℕ) :
    gridTime S N k = min ((k : ℝ) * (S / N)) S := by rfl

theorem gridTime_zero (S : ℝ) (hS : 0 ≤ S) (N : ℕ) : gridTime S N 0 = 0 := by
  simp [gridTime_apply, hS]

theorem gridTime_mem {S : ℝ} (hS : 0 ≤ S) (N k : ℕ) : gridTime S N k ∈ Icc 0 S :=
  ⟨le_min (mul_nonneg (Nat.cast_nonneg k) (div_nonneg hS (Nat.cast_nonneg N))) hS, min_le_right _ _⟩

theorem gridTime_eq_mul {S : ℝ} (hS : 0 ≤ S) {N k : ℕ} (hN : 0 < N) (hk : k ≤ N) :
    gridTime S N k = (k : ℝ) * (S / N) := by
  rw [gridTime_apply, min_eq_left]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  calc (k : ℝ) * (S / N) ≤ (N : ℝ) * (S / N) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (div_nonneg hS hNpos.le)
    _ = S := mul_div_cancel₀ S hNpos.ne'

theorem abs_sub_le_of_contDiffOn {S M : ℝ} (hS : 0 < S) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 S)) (hM : ∀ s ∈ Icc 0 S, |derivWithin f (Icc 0 S) s| ≤ M)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 S) (hs₂ : s₂ ∈ Icc 0 S) :
    |f s₂ - f s₁| ≤ M * |s₂ - s₁| := by
  have hle : ∀ a b : ℝ, a ∈ Icc 0 S → b ∈ Icc 0 S → a ≤ b → |f b - f a| ≤ M * (b - a) := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Icc 0 S := Icc_subset_Icc ha.1 hb.2
    have hd : ∀ s ∈ Ioo a b, HasDerivAt f (derivWithin f (Icc 0 S) s) s := fun s hs ↦ by
      have hs0S : s ∈ Ioo 0 S := ⟨lt_of_le_of_lt ha.1 hs.1, lt_of_lt_of_le hs.2 hb.2⟩
      exact ((hf.differentiableOn one_ne_zero s
        (Ioo_subset_Icc_self hs0S)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hs0S.1 hs0S.2)
    have hcd : ContinuousOn (derivWithin f (Icc 0 S)) (Icc 0 S) :=
      hf.continuousOn_derivWithin (uniqueDiffOn_Icc hS) le_rfl
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hf.continuousOn.mono hsub) hd ((hcd.mono hsub).intervalIntegrable_of_Icc hab)
    rw [← hftc]
    have hpt : ∀ s ∈ Ioc a b, ‖derivWithin f (Icc 0 S) s‖ ≤ M := fun s hs ↦ by
      rw [Real.norm_eq_abs]; exact hM s (hsub ⟨hs.1.le, hs.2⟩)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall hpt) (intervalIntegrable_const (μ := volume))
    simpa only [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      hnorm
  rcases le_total s₁ s₂ with h12 | h21
  · rw [abs_of_nonneg (sub_nonneg.2 h12)]; exact hle s₁ s₂ hs₁ hs₂ h12
  · rw [← neg_sub (f s₁) (f s₂), abs_neg, abs_sub_comm s₂ s₁, abs_of_nonneg (sub_nonneg.2 h21)]
    exact hle s₂ s₁ hs₂ hs₁ h21

theorem abs_secondDiff_le_of_contDiffOn {S M τ s : ℝ} (hS : 0 < S) (hτ : 0 < τ)
    (hs0 : s ∈ Icc 0 S) (hs2 : s + 2 * τ ∈ Icc 0 S) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 S))
    (hM : ∀ r ∈ Icc 0 S, |iteratedDerivWithin 2 f (Icc 0 S) r| ≤ M) :
    |(f (s + 2 * τ) - 2 * f (s + τ) + f s) / τ ^ 2| ≤ M := by
  have hu : UniqueDiffOn ℝ (Icc 0 S) := uniqueDiffOn_Icc hS
  have hf1 : ContDiffOn ℝ 1 (derivWithin f (Icc 0 S)) (Icc 0 S) := hf.derivWithin hu (by norm_num)
  have hf1c : ContinuousOn (derivWithin f (Icc 0 S)) (Icc 0 S) := hf1.continuousOn
  have hM' : ∀ r ∈ Icc 0 S, |derivWithin (derivWithin f (Icc 0 S)) (Icc 0 S) r| ≤ M := by
    intro r hr; simpa [iteratedDerivWithin_succ] using hM r hr
  have hs1 : s + τ ∈ Icc 0 S := ⟨by linarith [hs0.1], by linarith [hs2.2]⟩
  have hftc : ∀ a ∈ Icc 0 S, a + τ ∈ Icc 0 S →
      f (a + τ) - f a = ∫ u in (0 : ℝ)..τ, derivWithin f (Icc 0 S) (a + u) := fun a ha haτ ↦ by
    have hsub : Icc a (a + τ) ⊆ Icc 0 S := Icc_subset_Icc ha.1 haτ.2
    have hd : ∀ r ∈ Ioo a (a + τ), HasDerivAt f (derivWithin f (Icc 0 S) r) r := fun r hr ↦ by
      have hr0S : r ∈ Ioo 0 S := ⟨lt_of_le_of_lt ha.1 hr.1, lt_of_lt_of_le hr.2 haτ.2⟩
      exact ((hf.differentiableOn two_ne_zero r
        (Ioo_subset_Icc_self hr0S)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hr0S.1 hr0S.2)
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      (hf.continuousOn.mono hsub) hd ((hf1c.mono hsub).intervalIntegrable_of_Icc (by linarith))
    rw [← heq, intervalIntegral.integral_comp_add_left (derivWithin f (Icc 0 S)) a]; simp
  have hi1 : IntervalIntegrable (fun u ↦ derivWithin f (Icc 0 S) (s + τ + u)) volume 0 τ :=
    (hf1c.comp (continuous_const_add (s + τ)).continuousOn fun u hu ↦
      ⟨by linarith [hs1.1, hu.1], by linarith [hs2.2, hu.2]⟩).intervalIntegrable_of_Icc hτ.le
  have hi0 : IntervalIntegrable (fun u ↦ derivWithin f (Icc 0 S) (s + u)) volume 0 τ :=
    (hf1c.comp (continuous_const_add s).continuousOn fun u hu ↦
      ⟨by linarith [hs0.1, hu.1], by linarith [hs1.2, hu.2]⟩).intervalIntegrable_of_Icc hτ.le
  have hdiff : f (s + 2 * τ) - 2 * f (s + τ) + f s =
      ∫ u in (0 : ℝ)..τ, (derivWithin f (Icc 0 S) (s + τ + u) -
        derivWithin f (Icc 0 S) (s + u)) := by
    rw [intervalIntegral.integral_sub hi1 hi0, ← hftc (s + τ) hs1 (by convert hs2 using 1; ring),
      ← hftc s hs0 hs1, show s + 2 * τ = (s + τ) + τ by ring]; ring
  have hpt : ∀ u ∈ Ioc (0 : ℝ) τ,
      ‖derivWithin f (Icc 0 S) (s + τ + u) - derivWithin f (Icc 0 S) (s + u)‖ ≤ M * τ :=
    fun u hu ↦ by
      have hsl := abs_sub_le_of_contDiffOn (s₁ := s + u) (s₂ := s + τ + u) hS hf1 hM'
        ⟨by linarith [hs0.1, hu.1], by linarith [hs1.2, hu.2]⟩
        ⟨by linarith [hs1.1, hu.1], by linarith [hs2.2, hu.2]⟩
      rw [Real.norm_eq_abs]
      simpa only [show s + τ + u - (s + u) = τ by ring, abs_of_pos hτ] using hsl
  have hbd : |f (s + 2 * τ) - 2 * f (s + τ) + f s| ≤ M * τ ^ 2 := by
    rw [hdiff]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le hτ.le
      (Filter.Eventually.of_forall hpt) (intervalIntegrable_const (μ := volume))
    simp only [Real.norm_eq_abs, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm
    linarith [show τ * (M * τ) = M * τ ^ 2 by ring]
  rw [abs_div, abs_of_pos (sq_pos_of_pos hτ), div_le_iff₀ (sq_pos_of_pos hτ)]
  exact hbd

theorem gronwallUpperProd_le_exp {τ : ℝ} {a : ℕ → ℝ} {k : ℕ}
    (ha : ∀ j ∈ Finset.Icc 1 k, 0 ≤ τ * a j ∧ τ * a j ≤ 1 / 2) :
    gronwallUpperProd τ a k ≤ Real.exp (2 * ∑ j ∈ Finset.Icc 1 k, τ * a j) := by
  rw [gronwallUpperProd_apply, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun j hj ↦ inv_nonneg.2 (by linarith [(ha j hj).2]))
    (fun j hj ↦ ?_)
  obtain ⟨h0, hhalf⟩ := ha j hj
  have hmul : 1 ≤ (1 - τ * a j) * (1 + 2 * (τ * a j)) := by
    have hsq : 0 ≤ τ * a j * (1 - 2 * (τ * a j)) := mul_nonneg h0 (by linarith)
    linarith
  have hinv : (1 - τ * a j)⁻¹ ≤ 1 + 2 * (τ * a j) := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith : 0 < 1 - τ * a j)]; linarith
  exact hinv.trans (by simpa [add_comm] using Real.add_one_le_exp (2 * (τ * a j)))

theorem step_inhom_gronwall_bound {τ : ℝ} {a b r z : ℕ → ℝ} {n : ℕ}
    (ha : ∀ j ∈ Finset.Icc 1 n, 0 ≤ τ * a j) (hb : ∀ j ∈ Finset.Icc 1 n, 0 ≤ τ * b j)
    (hab : ∀ j ∈ Finset.Icc 1 n, τ * (a j + b j) ≤ 1 / 2)
    (hr : ∀ j ∈ Finset.Icc 1 n, 0 ≤ τ * r j) (hz : ∀ m ≤ n, 0 ≤ z m)
    (hstep : ∀ j ∈ Finset.Icc 1 n, (1 - τ * a j) * z j ≤ (1 + τ * b j) * z (j - 1) + τ * r j) :
    ∀ k ≤ n, z k ≤ Real.exp (2 * ∑ j ∈ Finset.Icc 1 k, τ * (a j + b j)) *
      (z 0 + 2 * ∑ j ∈ Finset.Icc 1 k, τ * r j) := by
  have hprod : ∀ k ≤ n, z k ≤ gronwallUpperProd τ (fun j ↦ a j + b j) k *
      (z 0 + 2 * ∑ j ∈ Finset.Icc 1 k, τ * r j) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 : k + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.2 ⟨by omega, hk⟩
      have ha_pos : 0 < 1 - τ * a (k + 1) := by linarith [hb (k + 1) hk1, hab (k + 1) hk1]
      have hhalf_a : 1 / 2 ≤ 1 - τ * a (k + 1) := by linarith [hb (k + 1) hk1, hab (k + 1) hk1]
      have hab_pos : 0 < 1 - τ * (a (k + 1) + b (k + 1)) := by linarith [hab (k + 1) hk1]
      have hq : (1 + τ * b (k + 1)) / (1 - τ * a (k + 1)) ≤
          (1 - τ * (a (k + 1) + b (k + 1)))⁻¹ := by
        rw [div_le_iff₀ ha_pos, inv_eq_one_div, one_div_mul_eq_div, le_div_iff₀ hab_pos]
        have hnn : 0 ≤ (τ * b (k + 1)) * (τ * (a (k + 1) + b (k + 1))) :=
          mul_nonneg (hb (k + 1) hk1) (by linarith [ha (k + 1) hk1, hb (k + 1) hk1])
        linarith
      have hdiv : z (k + 1) ≤ ((1 + τ * b (k + 1)) / (1 - τ * a (k + 1))) * z k +
          (τ * r (k + 1)) / (1 - τ * a (k + 1)) := by
        have hs := hstep (k + 1) hk1; simp only [Nat.add_sub_cancel] at hs
        rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ ha_pos]
        linarith
      have h1 := mul_le_mul_of_nonneg_right hq (hz k (Nat.le_of_succ_le hk))
      have h2 : (τ * r (k + 1)) / (1 - τ * a (k + 1)) ≤ 2 * (τ * r (k + 1)) := by
        rw [div_le_iff₀ ha_pos]; nlinarith [hr (k + 1) hk1, hhalf_a]
      have hrec : z (k + 1) ≤ (1 - τ * (a (k + 1) + b (k + 1)))⁻¹ * z k +
          2 * (τ * r (k + 1)) := hdiv.trans (add_le_add h1 h2)
      have hG_ge : 1 ≤ gronwallUpperProd τ (fun j ↦ a j + b j) (k + 1) := by
        rw [gronwallUpperProd_apply]
        refine Finset.one_le_prod₀ fun j hj ↦ ?_
        have hjn : j ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2.trans hk⟩
        have h0 : 0 ≤ τ * (a j + b j) := by linarith [ha j hjn, hb j hjn]
        rw [one_le_inv₀ (by linarith [hab j hjn])]; linarith
      have hind := ih (Nat.le_of_succ_le hk)
      have hmul_inv : 0 ≤ (1 - τ * (a (k + 1) + b (k + 1)))⁻¹ := inv_nonneg.2 hab_pos.le
      have htail : 2 * (τ * r (k + 1)) ≤ gronwallUpperProd τ (fun j ↦ a j + b j) (k + 1) *
          (2 * (τ * r (k + 1))) :=
        le_mul_of_one_le_left (mul_nonneg (by norm_num) (hr (k + 1) hk1)) hG_ge
      calc z (k + 1)
          ≤ (1 - τ * (a (k + 1) + b (k + 1)))⁻¹ * (gronwallUpperProd τ (fun j ↦ a j + b j) k *
              (z 0 + 2 * ∑ j ∈ Finset.Icc 1 k, τ * r j)) + 2 * (τ * r (k + 1)) :=
            hrec.trans (add_le_add (mul_le_mul_of_nonneg_left hind hmul_inv) le_rfl)
        _ = gronwallUpperProd τ (fun j ↦ a j + b j) (k + 1) *
              (z 0 + 2 * ∑ j ∈ Finset.Icc 1 k, τ * r j) + 2 * (τ * r (k + 1)) := by
            rw [gronwallUpperProd_succ]; ring
        _ ≤ gronwallUpperProd τ (fun j ↦ a j + b j) (k + 1) *
              (z 0 + 2 * ∑ j ∈ Finset.Icc 1 k, τ * r j) +
              gronwallUpperProd τ (fun j ↦ a j + b j) (k + 1) * (2 * (τ * r (k + 1))) :=
            add_le_add le_rfl htail
        _ = gronwallUpperProd τ (fun j ↦ a j + b j) (k + 1) *
              (z 0 + 2 * ∑ j ∈ Finset.Icc 1 (k + 1), τ * r j) := by
            rw [Finset.sum_Icc_succ_top (Nat.succ_pos k)]; ring
  intro k hk
  have hexp : gronwallUpperProd τ (fun j ↦ a j + b j) k ≤
      Real.exp (2 * ∑ j ∈ Finset.Icc 1 k, τ * (a j + b j)) := by
    refine gronwallUpperProd_le_exp fun j hj ↦ ?_
    have hjn : j ∈ Finset.Icc 1 n :=
      Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2.trans hk⟩
    exact ⟨by linarith [ha j hjn, hb j hjn], hab j hjn⟩
  have hsum_nn : 0 ≤ z 0 + 2 * ∑ j ∈ Finset.Icc 1 k, τ * r j :=
    add_nonneg (hz 0 (Nat.zero_le n)) (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j hj ↦
      hr j (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2.trans hk⟩)))
  exact (hprod k hk).trans (mul_le_mul_of_nonneg_right hexp hsum_nn)

end GridAndGronwall

section WeightedHelpers

private lemma hasDerivAt_star_c {g : ℝ → ℂ} {g' : ℂ} {x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ star (g y)) (star g') x :=
  Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x hg

private lemma hasDerivAt_re_pair {g h : ℝ → ℂ} {g' h' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun y ↦ (g y * star (h y)).re) (g' * star (h x) + g x * star h').re x :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hg.mul (hasDerivAt_star_c hh))

private lemma hasDerivAt_im_pair {g h : ℝ → ℂ} {g' h' : ℂ} {x : ℝ}
    (hg : HasDerivAt g g' x) (hh : HasDerivAt h h' x) :
    HasDerivAt (fun y ↦ (g y * star (h y)).im) (g' * star (h x) + g x * star h').im x :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hg.mul (hasDerivAt_star_c hh))

theorem l2SqNorm_le_weighted_exp {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    l2SqNorm f ≤ weightedL2SqNorm Real.exp f :=
  l2SqNorm_le_weightedL2SqNorm ((hf.norm.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((Real.continuous_exp.continuousOn.mul (hf.norm.pow 2)).intervalIntegrable_of_Icc zero_le_one)
    fun _ hx ↦ Real.one_le_exp hx.1

theorem weighted_exp_le_l2SqNorm {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) :
    weightedL2SqNorm Real.exp f ≤ Real.exp 1 * l2SqNorm f :=
  weightedL2SqNorm_le_const_mul_l2SqNorm ((hf.norm.pow 2).intervalIntegrable_of_Icc zero_le_one)
    ((Real.continuous_exp.continuousOn.mul (hf.norm.pow 2)).intervalIntegrable_of_Icc zero_le_one)
    fun _ hx ↦ Real.exp_le_exp.2 hx.2

theorem exp_weighted_im_le_young {ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, Real.exp x * (f x * star (g x)).im ≤
      (ε / 2) * weightedL2SqNorm Real.exp f + (1 / (2 * ε)) * weightedL2SqNorm Real.exp g := by
  have hexp : ContinuousOn Real.exp (Icc 0 1) := Real.continuous_exp.continuousOn
  have h1 : IntervalIntegrable (fun x ↦ Real.exp x * (f x * star (g x)).im) volume 0 1 :=
    (hexp.mul (Complex.imCLM.continuous.comp_continuousOn
      (hf.mul hg.star))).intervalIntegrable_of_Icc zero_le_one
  have hf2 : IntervalIntegrable (fun x ↦ Real.exp x * ‖f x‖ ^ 2) volume 0 1 :=
    (hexp.mul (hf.norm.pow 2)).intervalIntegrable_of_Icc zero_le_one
  have hg2 : IntervalIntegrable (fun x ↦ Real.exp x * ‖g x‖ ^ 2) volume 0 1 :=
    (hexp.mul (hg.norm.pow 2)).intervalIntegrable_of_Icc zero_le_one
  rw [weightedL2SqNorm_apply, weightedL2SqNorm_apply, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add (hf2.const_mul _)
    (hg2.const_mul _)]
  refine intervalIntegral.integral_mono_on zero_le_one h1
    ((hf2.const_mul _).add (hg2.const_mul _)) fun x _ ↦ ?_
  have him : (f x * star (g x)).im ≤ ‖f x‖ * ‖g x‖ := by
    calc (f x * star (g x)).im ≤ ‖f x * star (g x)‖ :=
          (le_abs_self _).trans (Complex.abs_im_le_norm _)
      _ = ‖f x‖ * ‖g x‖ := by rw [norm_mul, norm_star]
  have hy : ‖f x‖ * ‖g x‖ ≤ (ε / 2) * ‖f x‖ ^ 2 + (1 / (2 * ε)) * ‖g x‖ ^ 2 := by
    have hsq : 0 ≤ (ε * ‖f x‖ - ‖g x‖) ^ 2 / (2 * ε) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (ε / 2) * ‖f x‖ ^ 2 + (1 / (2 * ε)) * ‖g x‖ ^ 2 - ‖f x‖ * ‖g x‖ =
        (ε * ‖f x‖ - ‖g x‖) ^ 2 / (2 * ε) := by field_simp [hε.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left (him.trans hy) (Real.exp_pos x).le
  linarith

theorem exp_weighted_re_le_young {ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, Real.exp x * (f x * star (g x)).re ≤
      (ε / 2) * weightedL2SqNorm Real.exp f + (1 / (2 * ε)) * weightedL2SqNorm Real.exp g := by
  have h := exp_weighted_im_le_young hε (f := fun x ↦ Complex.I * f x) (g := g)
    (continuousOn_const.mul hf) hg
  have hnorm : weightedL2SqNorm Real.exp (fun x ↦ Complex.I * f x) =
      weightedL2SqNorm Real.exp f := by simp [weightedL2SqNorm_apply]
  rw [hnorm] at h
  refine le_trans (le_of_eq (intervalIntegral.integral_congr fun x _ ↦ ?_)) h
  simp [mul_assoc]

theorem l2_integral_norm_mul_le_sqrt {f g : ℝ → ℂ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) :
    (∫ x in (0 : ℝ)..1, ‖f x‖ * ‖g x‖) ≤ √(l2SqNorm f) * √(l2SqNorm g) := by
  let a := √(l2SqNorm f); let b := √(l2SqNorm g)
  have ha0 := l2SqNorm_nonneg f; have hb0 := l2SqNorm_nonneg g
  rcases eq_or_lt_of_le ha0 with ha_z | ha_pos
  · have h0 : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ * ‖g x‖ = 0 := fun x hx ↦ by
      rw [eq_zero_on_Icc_of_l2SqNorm_eq_zero hf ha_z.symm hx, norm_zero, zero_mul]
    rw [intervalIntegral.integral_congr fun x hx ↦ h0 x (by rwa [uIcc_of_le zero_le_one] at hx),
      intervalIntegral.integral_zero]; positivity
  rcases eq_or_lt_of_le hb0 with hb_z | hb_pos
  · have h0 : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ * ‖g x‖ = 0 := fun x hx ↦ by
      rw [eq_zero_on_Icc_of_l2SqNorm_eq_zero hg hb_z.symm hx, norm_zero, mul_zero]
    rw [intervalIntegral.integral_congr fun x hx ↦ h0 x (by rwa [uIcc_of_le zero_le_one] at hx),
      intervalIntegral.integral_zero]; positivity
  have ha2 : a ^ 2 = l2SqNorm f := Real.sq_sqrt ha0
  have hb2 : b ^ 2 = l2SqNorm g := Real.sq_sqrt hb0
  have hf2 : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume 0 1 :=
    (hf.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hg2 : IntervalIntegrable (fun x ↦ ‖g x‖ ^ 2) volume 0 1 :=
    (hg.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hfg : IntervalIntegrable (fun x ↦ ‖f x‖ * ‖g x‖) volume 0 1 :=
    (hf.norm.mul hg.norm).intervalIntegrable_of_Icc zero_le_one
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..1,
      (b ^ 2 * ‖f x‖ ^ 2 + a ^ 2 * ‖g x‖ ^ 2 - 2 * a * b * (‖f x‖ * ‖g x‖)) :=
    intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ by
      have hsq : 0 ≤ (b * ‖f x‖ - a * ‖g x‖) ^ 2 := sq_nonneg _; linarith
  rw [intervalIntegral.integral_sub ((hf2.const_mul _).add (hg2.const_mul _))
    (hfg.const_mul _), intervalIntegral.integral_add (hf2.const_mul _) (hg2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← l2SqNorm_apply f, ← l2SqNorm_apply g, ← ha2, ← hb2]
    at hnn
  have hmul : 2 * a * b * (∫ x in (0 : ℝ)..1, ‖f x‖ * ‖g x‖) ≤ (2 * a * b) * (a * b) := by linarith
  exact le_of_mul_le_mul_left hmul (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 ha_pos))
    (Real.sqrt_pos.2 hb_pos))

theorem weighted_ibp_d2_im {f₁ f₂ g₀ g₁ : ℝ → ℂ}
    (hf1 : ContinuousOn f₁ (Icc 0 1)) (hf2 : ContinuousOn f₂ (Icc 0 1))
    (hg0 : ContinuousOn g₀ (Icc 0 1)) (hg1 : ContinuousOn g₁ (Icc 0 1))
    (hdf : ∀ x ∈ Ioo 0 1, HasDerivAt f₁ (f₂ x) x)
    (hdg : ∀ x ∈ Ioo 0 1, HasDerivAt g₀ (g₁ x) x)
    (hb0 : g₀ 0 = 0) (hb1 : g₀ 1 = 0) :
    ∫ x in (0 : ℝ)..1, Real.exp x * (f₂ x * star (g₀ x)).im =
      -∫ x in (0 : ℝ)..1, Real.exp x * (f₁ x * star (g₀ x) + f₁ x * star (g₁ x)).im := by
  let F : ℝ → ℝ := fun x ↦ Real.exp x * (f₁ x * star (g₀ x)).im
  let F' : ℝ → ℝ := fun x ↦ Real.exp x * (f₂ x * star (g₀ x)).im +
    Real.exp x * (f₁ x * star (g₀ x) + f₁ x * star (g₁ x)).im
  have hexp : ContinuousOn Real.exp (Icc 0 1) := Real.continuous_exp.continuousOn
  have hFc : ContinuousOn F (Icc 0 1) :=
    hexp.mul (Complex.imCLM.continuous.comp_continuousOn (hf1.mul hg0.star))
  have hFd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x := fun x hx ↦ by
    refine ((Real.hasDerivAt_exp x).mul (hasDerivAt_im_pair (hdf x hx) (hdg x hx))).congr_deriv ?_
    simp only [F', Complex.add_im]; ring
  have hi1 : IntervalIntegrable (fun x ↦ Real.exp x * (f₂ x * star (g₀ x)).im) volume 0 1 :=
    (hexp.mul (Complex.imCLM.continuous.comp_continuousOn
      (hf2.mul hg0.star))).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ Real.exp x *
      (f₁ x * star (g₀ x) + f₁ x * star (g₁ x)).im) volume 0 1 :=
    (hexp.mul (Complex.imCLM.continuous.comp_continuousOn
      ((hf1.mul hg0.star).add (hf1.mul hg1.star)))).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFc hFd
    (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, show F 1 = 0 by simp [F, hb1],
    show F 0 = 0 by simp [F, hb0], sub_zero] at hftc
  linarith

theorem l2_deriv_sq_le_l2_mul_l2_d2 {f₀ f₁ f₂ : ℝ → ℂ}
    (hf0 : ContinuousOn f₀ (Icc 0 1)) (hf1 : ContinuousOn f₁ (Icc 0 1))
    (hf2 : ContinuousOn f₂ (Icc 0 1))
    (hd : ∀ x ∈ Ioo 0 1, HasDerivAt f₀ (f₁ x) x ∧ HasDerivAt f₁ (f₂ x) x)
    (hb0 : f₀ 0 = 0) (hb1 : f₀ 1 = 0) :
    l2SqNorm f₁ ≤ √(l2SqNorm f₀) * √(l2SqNorm f₂) := by
  let F : ℝ → ℝ := fun x ↦ (f₁ x * star (f₀ x)).re
  let F' : ℝ → ℝ := fun x ↦ (f₂ x * star (f₀ x)).re + ‖f₁ x‖ ^ 2
  have hFc : ContinuousOn F (Icc 0 1) :=
    Complex.reCLM.continuous.comp_continuousOn (hf1.mul hf0.star)
  have hFd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (F' x) x := fun x hx ↦ by
    obtain ⟨d0, d1⟩ := hd x hx
    refine (hasDerivAt_re_pair d1 d0).congr_deriv ?_
    have hself : (f₁ x * star (f₁ x)).re = ‖f₁ x‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [Complex.add_re, hself]
  have hi1 : IntervalIntegrable (fun x ↦ (f₂ x * star (f₀ x)).re) volume 0 1 :=
    (Complex.reCLM.continuous.comp_continuousOn
      (hf2.mul hf0.star)).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ ‖f₁ x‖ ^ 2) volume 0 1 :=
    (hf1.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFc hFd
    (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, show F 1 = 0 by simp [F, hb1],
    show F 0 = 0 by simp [F, hb0], sub_zero, ← l2SqNorm_apply f₁] at hftc
  have hle : l2SqNorm f₁ ≤ ∫ x in (0 : ℝ)..1, ‖f₂ x‖ * ‖f₀ x‖ := by
    rw [show l2SqNorm f₁ = ∫ x in (0 : ℝ)..1, -(f₂ x * star (f₀ x)).re by
      rw [intervalIntegral.integral_neg]; linarith]
    refine intervalIntegral.integral_mono_on zero_le_one hi1.neg
      ((hf2.norm.mul hf0.norm).intervalIntegrable_of_Icc zero_le_one) fun x _ ↦ ?_
    have h1 := Complex.abs_re_le_norm (f₂ x * star (f₀ x))
    rw [norm_mul, norm_star] at h1; linarith [neg_le_abs (f₂ x * star (f₀ x)).re]
  exact hle.trans ((l2_integral_norm_mul_le_sqrt hf2 hf0).trans_eq (mul_comm _ _))

theorem agmon_no_bc {f₀ f₁ : ℝ → ℂ} (hf0 : ContinuousOn f₀ (Icc 0 1))
    (hf1 : ContinuousOn f₁ (Icc 0 1)) (hd : ∀ x ∈ Ioo 0 1, HasDerivAt f₀ (f₁ x) x)
    {x : ℝ} (hx : x ∈ Icc 0 1) :
    ‖f₀ x‖ ^ 2 ≤ l2SqNorm f₀ + 2 * √(l2SqNorm f₀) * √(l2SqNorm f₁) := by
  have hint : IntervalIntegrable (fun t ↦ 2 * (f₁ t * star (f₀ t)).re) volume 0 1 :=
    (continuousOn_const.mul (Complex.reCLM.continuous.comp_continuousOn
      (hf1.mul hf0.star))).intervalIntegrable_of_Icc zero_le_one
  have hint_abs : IntervalIntegrable (fun t ↦ 2 * (‖f₁ t‖ * ‖f₀ t‖)) volume 0 1 :=
    (continuousOn_const.mul (hf1.norm.mul hf0.norm)).intervalIntegrable_of_Icc zero_le_one
  have hd_norm : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun z ↦ ‖f₀ z‖ ^ 2) (2 * (f₁ t * star (f₀ t)).re) t := fun t ht ↦ by
    rw [show (fun z ↦ ‖f₀ z‖ ^ 2) = fun z ↦ (f₀ z * star (f₀ z)).re from funext fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]]
    refine (hasDerivAt_re_pair (hd t ht) (hd t ht)).congr_deriv ?_
    have hre : (f₀ t * star (f₁ t)).re = (f₁ t * star (f₀ t)).re := by
      rw [← Complex.conj_re (f₁ t * star (f₀ t)), ← Complex.star_def]; simp [mul_comm]
    rw [Complex.add_re, hre]; ring
  have hcs_int : ∫ t in (0 : ℝ)..1, 2 * (‖f₁ t‖ * ‖f₀ t‖) ≤
      2 * √(l2SqNorm f₀) * √(l2SqNorm f₁) := by
    rw [intervalIntegral.integral_const_mul]
    nlinarith [l2_integral_norm_mul_le_sqrt hf1 hf0, mul_comm (√(l2SqNorm f₁)) (√(l2SqNorm f₀))]
  have hpt : ∀ y ∈ Icc (0 : ℝ) 1,
      ‖f₀ x‖ ^ 2 ≤ ‖f₀ y‖ ^ 2 + 2 * √(l2SqNorm f₀) * √(l2SqNorm f₁) := fun y hy ↦ by
    rcases le_total y x with hyx | hxy
    · have hsub : uIcc y x ⊆ uIcc 0 1 := uIcc_subset_uIcc
        (by rw [uIcc_of_le zero_le_one]; exact hy) (by rw [uIcc_of_le zero_le_one]; exact hx)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hyx
        ((hf0.norm.pow 2).mono (Icc_subset_Icc hy.1 hx.2))
        (fun t ht ↦ hd_norm t ⟨lt_of_le_of_lt hy.1 ht.1, lt_of_lt_of_le ht.2 hx.2⟩)
        (hint.mono_set hsub)
      have h1 := intervalIntegral.integral_mono_on hyx (hint.mono_set hsub)
        (hint_abs.mono_set hsub) fun t _ ↦ by
          have hr := Complex.abs_re_le_norm (f₁ t * star (f₀ t))
          rw [norm_mul, norm_star] at hr; linarith [le_abs_self (f₁ t * star (f₀ t)).re]
      have h2 := intervalIntegral.integral_mono_interval hy.1 hyx hx.2
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hint_abs
      change _ = ‖f₀ x‖ ^ 2 - ‖f₀ y‖ ^ 2 at hftc
      linarith
    · have hsub : uIcc x y ⊆ uIcc 0 1 := uIcc_subset_uIcc
        (by rw [uIcc_of_le zero_le_one]; exact hx) (by rw [uIcc_of_le zero_le_one]; exact hy)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
        ((hf0.norm.pow 2).mono (Icc_subset_Icc hx.1 hy.2))
        (fun t ht ↦ hd_norm t ⟨lt_of_le_of_lt hx.1 ht.1, lt_of_lt_of_le ht.2 hy.2⟩)
        (hint.mono_set hsub)
      have h1 := intervalIntegral.integral_mono_on hxy (hint.neg.mono_set hsub)
        (hint_abs.mono_set hsub) fun t _ ↦ by
          dsimp only [Pi.neg_apply]
          have hr := Complex.abs_re_le_norm (f₁ t * star (f₀ t))
          rw [norm_mul, norm_star] at hr; linarith [neg_le_abs (f₁ t * star (f₀ t)).re]
      simp only [Pi.neg_apply, intervalIntegral.integral_neg] at h1
      have h2 := intervalIntegral.integral_mono_interval hx.1 hxy hy.2
        (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) hint_abs
      change _ = ‖f₀ y‖ ^ 2 - ‖f₀ x‖ ^ 2 at hftc
      linarith
  have hi_0 : IntervalIntegrable (fun y ↦ ‖f₀ y‖ ^ 2) volume 0 1 :=
    (hf0.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hint_m := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    (hi_0.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_add hi_0 intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    sub_zero, one_smul, smul_eq_mul, one_mul, ← l2SqNorm_apply f₀] at hint_m
  exact hint_m

theorem exp_weighted_im_le_sqrt {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    ∫ x in (0 : ℝ)..1, Real.exp x * (f x * star (g x)).im ≤
      √(weightedL2SqNorm Real.exp f) * √(weightedL2SqNorm Real.exp g) := by
  let w : ℝ → ℂ := fun x ↦ (Real.sqrt (Real.exp x) : ℂ)
  have hwc : ContinuousOn w (Icc 0 1) :=
    Complex.continuous_ofReal.comp_continuousOn Real.continuous_exp.continuousOn.sqrt
  let F : ℝ → ℂ := fun x ↦ w x * f x
  let G : ℝ → ℂ := fun x ↦ w x * g x
  have hFc : ContinuousOn F (Icc 0 1) := hwc.mul hf
  have hGc : ContinuousOn G (Icc 0 1) := hwc.mul hg
  have hF_norm : ∀ x, ‖F x‖ ^ 2 = Real.exp x * ‖f x‖ ^ 2 := fun x ↦ by
    dsimp [F, w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (Real.exp_pos x).le]
  have hG_norm : ∀ x, ‖G x‖ ^ 2 = Real.exp x * ‖g x‖ ^ 2 := fun x ↦ by
    dsimp [G, w]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (Real.exp_pos x).le]
  have hlF : l2SqNorm F = weightedL2SqNorm Real.exp f := by
    simp only [l2SqNorm_apply, weightedL2SqNorm_apply, hF_norm]
  have hlG : l2SqNorm G = weightedL2SqNorm Real.exp g := by
    simp only [l2SqNorm_apply, weightedL2SqNorm_apply, hG_norm]
  have hexp : ContinuousOn Real.exp (Icc 0 1) := Real.continuous_exp.continuousOn
  have hi1 : IntervalIntegrable (fun x ↦ Real.exp x * (f x * star (g x)).im) volume 0 1 :=
    (hexp.mul (Complex.imCLM.continuous.comp_continuousOn
      (hf.mul hg.star))).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun x ↦ ‖F x‖ * ‖G x‖) volume 0 1 :=
    (hFc.norm.mul hGc.norm).intervalIntegrable_of_Icc zero_le_one
  have hmono : ∫ x in (0 : ℝ)..1, Real.exp x * (f x * star (g x)).im ≤
      ∫ x in (0 : ℝ)..1, ‖F x‖ * ‖G x‖ := by
    refine intervalIntegral.integral_mono_on zero_le_one hi1 hi2 fun x _ ↦ ?_
    have him : (f x * star (g x)).im ≤ ‖f x‖ * ‖g x‖ := by
      calc (f x * star (g x)).im ≤ ‖f x * star (g x)‖ :=
            (le_abs_self _).trans (Complex.abs_im_le_norm _)
        _ = ‖f x‖ * ‖g x‖ := by rw [norm_mul, norm_star]
    have hprod : ‖F x‖ * ‖G x‖ = Real.exp x * (‖f x‖ * ‖g x‖) := by
      dsimp [F, G, w]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (Real.exp x) * ‖f x‖ * (Real.sqrt (Real.exp x) * ‖g x‖)
          = (Real.sqrt (Real.exp x) * Real.sqrt (Real.exp x)) * (‖f x‖ * ‖g x‖) := by ring
        _ = Real.exp x * (‖f x‖ * ‖g x‖) := by rw [Real.mul_self_sqrt (Real.exp_pos x).le]
    rw [hprod]
    exact mul_le_mul_of_nonneg_left him (Real.exp_pos x).le
  exact hmono.trans ((l2_integral_norm_mul_le_sqrt hFc hGc).trans_eq (by rw [hlF, hlG]))

theorem sqrt_l2SqNorm_add_le {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    √(l2SqNorm (fun x ↦ f x + g x)) ≤ √(l2SqNorm f) + √(l2SqNorm g) := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hf2 : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume 0 1 :=
    (hf.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hg2 : IntervalIntegrable (fun x ↦ ‖g x‖ ^ 2) volume 0 1 :=
    (hg.norm.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hfg : IntervalIntegrable (fun x ↦ 2 * (‖f x‖ * ‖g x‖)) volume 0 1 :=
    (continuousOn_const.mul (hf.norm.mul hg.norm)).intervalIntegrable_of_Icc zero_le_one
  have hmono : l2SqNorm (fun x ↦ f x + g x) ≤
      ∫ x in (0 : ℝ)..1, (‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖) + ‖g x‖ ^ 2) := by
    rw [l2SqNorm_apply]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hf.add hg).norm.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((hf2.add hfg).add hg2) fun x _ ↦ ?_
    have h1 := norm_add_le (f x) (g x)
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith [show (‖f x‖ + ‖g x‖) ^ 2 = ‖f x‖ ^ 2 + 2 * (‖f x‖ * ‖g x‖) + ‖g x‖ ^ 2 by ring]
  rw [intervalIntegral.integral_add (hf2.add hfg) hg2, intervalIntegral.integral_add hf2 hfg,
    intervalIntegral.integral_const_mul, ← l2SqNorm_apply f, ← l2SqNorm_apply g] at hmono
  have hcs := l2_integral_norm_mul_le_sqrt hf hg
  have hsq : (√(l2SqNorm f) + √(l2SqNorm g)) ^ 2 =
      l2SqNorm f + 2 * (√(l2SqNorm f) * √(l2SqNorm g)) + l2SqNorm g := by
    rw [add_sq, Real.sq_sqrt (l2SqNorm_nonneg f), Real.sq_sqrt (l2SqNorm_nonneg g)]; ring
  linarith

theorem sqrt_l2SqNorm_sub_le {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1)) :
    √(l2SqNorm (fun x ↦ f x - g x)) ≤ √(l2SqNorm f) + √(l2SqNorm g) := by
  have hng : l2SqNorm (fun x ↦ -g x) = l2SqNorm g := by simp [l2SqNorm_apply]
  have hgc : ContinuousOn (fun x ↦ -g x) (Icc 0 1) := hg.neg
  simpa only [sub_eq_add_neg, hng] using sqrt_l2SqNorm_add_le hf hgc

theorem sqrt_l2SqNorm_const_mul (c : ℂ) (f : ℝ → ℂ) :
    √(l2SqNorm (fun x ↦ c * f x)) = ‖c‖ * √(l2SqNorm f) := by
  have heq : l2SqNorm (fun x ↦ c * f x) = ‖c‖ ^ 2 * l2SqNorm f := by
    simp only [l2SqNorm_apply, norm_mul, mul_pow, intervalIntegral.integral_const_mul]
  rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem sqrt_l2SqNorm_mul_le {w : ℝ → ℂ} {f : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ContinuousOn w (Icc 0 1)) (hf : ContinuousOn f (Icc 0 1))
    (hwM : ∀ x ∈ Icc 0 1, ‖w x‖ ≤ M) :
    √(l2SqNorm (fun x ↦ w x * f x)) ≤ M * √(l2SqNorm f) := by
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hM (Real.sqrt_nonneg _), ?_⟩
  have hmono : l2SqNorm (fun x ↦ w x * f x) ≤ M ^ 2 * l2SqNorm f := by
    rw [l2SqNorm_apply, l2SqNorm_apply, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (((hw.mul hf).norm.pow 2).intervalIntegrable_of_Icc zero_le_one)
      ((hf.norm.pow 2).intervalIntegrable_of_Icc zero_le_one |>.const_mul _) fun x hx ↦ ?_
    rw [norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hwM x hx) 2)
      (sq_nonneg _)
  rwa [mul_pow, Real.sq_sqrt (l2SqNorm_nonneg f)]

theorem sum_tau_sqrt_le {τ : ℝ} (hτ : 0 ≤ τ) {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, τ * √(a j) ≤ √((k : ℝ) * τ) * √(∑ j ∈ Finset.Icc 1 k, τ * a j) := by
  let A := √((k : ℝ) * τ); let B := √(∑ j ∈ Finset.Icc 1 k, τ * a j)
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 k, τ * a j :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg hτ (ha j)
  rcases eq_or_lt_of_le (mul_nonneg (Nat.cast_nonneg k) hτ) with hkτ_z | hkτ_pos
  · have hsum_z : ∑ j ∈ Finset.Icc 1 k, τ * √(a j) = 0 := by
      rcases mul_eq_zero.1 hkτ_z.symm with hk0 | rfl
      · have hk_z : k = 0 := by exact_mod_cast hk0
        subst hk_z; simp
      · simp
    rw [hsum_z]; positivity
  rcases eq_or_lt_of_le hsum_nn with hB_z | hB_pos
  · have hterm : ∀ j ∈ Finset.Icc 1 k, τ * √(a j) = 0 := fun j hj ↦ by
      have hj0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_nonneg hτ (ha i))).1
        hB_z.symm j hj
      rcases mul_eq_zero.1 hj0 with rfl | haj
      · simp
      · simp [haj]
    rw [Finset.sum_eq_zero hterm]; positivity
  have hA2 : A ^ 2 = (k : ℝ) * τ := Real.sq_sqrt hkτ_pos.le
  have hB2 : B ^ 2 = ∑ j ∈ Finset.Icc 1 k, τ * a j := Real.sq_sqrt hsum_nn
  have hsq : 0 ≤ ∑ j ∈ Finset.Icc 1 k, (A * √(τ * a j) - B * √τ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hid : (∑ j ∈ Finset.Icc 1 k, (A * √(τ * a j) - B * √τ) ^ 2) =
      A ^ 2 * (∑ j ∈ Finset.Icc 1 k, τ * a j) + B ^ 2 * ((k : ℝ) * τ) -
        2 * A * B * (∑ j ∈ Finset.Icc 1 k, τ * √(a j)) := by
    have hterm : ∀ j ∈ Finset.Icc 1 k, (A * √(τ * a j) - B * √τ) ^ 2 =
        A ^ 2 * (τ * a j) + B ^ 2 * τ - 2 * A * B * (τ * √(a j)) := fun j _ ↦ by
      have hr : √(τ * a j) * √τ = τ * √(a j) := by
        rw [Real.sqrt_mul hτ, mul_assoc, mul_comm (√(a j)), ← mul_assoc, Real.mul_self_sqrt hτ]
      rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hτ (ha j)), Real.sq_sqrt hτ]
      linear_combination -2 * A * B * hr
    have hs1 : ∑ j ∈ Finset.Icc 1 k, A ^ 2 * (τ * a j) = A ^ 2 * ∑ j ∈ Finset.Icc 1 k, τ * a j :=
      (Finset.mul_sum _ _ _).symm
    have hs2 : ∑ j ∈ Finset.Icc 1 k, 2 * A * B * (τ * √(a j)) =
        2 * A * B * ∑ j ∈ Finset.Icc 1 k, τ * √(a j) := (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs1, hs2,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    ring
  have hmul : 2 * A * B * (∑ j ∈ Finset.Icc 1 k, τ * √(a j)) ≤ (2 * A * B) * (A * B) := by
    rw [← hB2, ← hA2] at hid
    linarith
  exact le_of_mul_le_mul_left hmul (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 hkτ_pos))
    (Real.sqrt_pos.2 hB_pos))

/-- Pointwise identity `‖a‖² - ‖b‖² = ((a - b) * star a + b * star (a - b)).re`. -/
theorem norm_sq_sub_norm_sq_eq_re (a b : ℂ) :
    ‖a‖ ^ 2 - ‖b‖ ^ 2 = ((a - b) * star a + b * star (a - b)).re := by
  have ha : (a * star a).re = ‖a‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hb : (b * star b).re = ‖b‖ ^ 2 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hcancel : (b * star a).re = (a * star b).re := by
    rw [← Complex.conj_re (a * star b), ← Complex.star_def]; simp [mul_comm]
  simp only [sub_mul, mul_sub, star_sub, Complex.add_re, Complex.sub_re]
  linarith

/-- Second-order norm-square difference identity
`‖b + d₁‖² - 2 ‖b‖² + ‖b - d₂‖² = 2 ((d₁ - d₂) * star b).re + ‖d₁‖² + ‖d₂‖²`. -/
theorem norm_sq_second_diff_eq_re (b d₁ d₂ : ℂ) :
    ‖b + d₁‖ ^ 2 - 2 * ‖b‖ ^ 2 + ‖b - d₂‖ ^ 2 =
      2 * ((d₁ - d₂) * star b).re + ‖d₁‖ ^ 2 + ‖d₂‖ ^ 2 := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have h1 : (b * star d₁).re = (d₁ * star b).re := by
    rw [← Complex.conj_re (d₁ * star b), ← Complex.star_def]; simp [mul_comm]
  have h2 : (b * star d₂).re = (d₂ * star b).re := by
    rw [← Complex.conj_re (d₂ * star b), ← Complex.star_def]; simp [mul_comm]
  rw [hsq (b + d₁), hsq b, hsq (b - d₂), hsq d₁, hsq d₂]
  simp only [add_mul, mul_add, sub_mul, mul_sub, star_add, star_sub, Complex.add_re,
    Complex.sub_re, h1, h2]
  ring

end WeightedHelpers
end Papers.arxiv_2406_18793
