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

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2405_03431.EulerEnergyDecay
public import Papers.arxiv_2405_03431.FluidSystem
public import Papers.arxiv_2405_03431.GalerkinODE
public import Papers.arxiv_2405_03431.PeriodicFourier
public import Papers.arxiv_2405_03431.RelativisticEuler
public import Papers.arxiv_2405_03431.SymmetrizedEstimates
public import Papers.arxiv_2405_03431.SymmetrizedEuler
public import Papers.arxiv_2405_03431.SymmetrizedH2Bounds
public import Papers.arxiv_2405_03431.SymmetrizedTameH5
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Space-Time `C³` Solution Predicate, Uniqueness, and Jet Continuity for Symmetrized Euler

Defines `IsC3SymmEulerSolOn`, proves uniqueness on closed intervals (`symm_uniqueness_on_Icc`),
and proves all Fourier-projection and jet-evaluation continuity and uniform convergence lemmas
needed for Galerkin limit extraction under standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_03431

open MeasureTheory Set Filter
open scoped ContDiff

/-! ### 1. Space-Time $C^3$ / $H^5$ Symmetrized Euler Solution Predicate -/

/-- Space-time $C^3$ / $H^5$ periodic classical solution predicate for the symmetrized cosmological
Euler system `(symmF, symmG)` on a time set `S`. -/
def IsC3SymmEulerSolOn (wSrc : ℝ → ℝ) (α K : ℝ) (S : Set ℝ) (w z : ℝ → ℝ → ℝ) : Prop :=
  IsSymmEulerSolutionOn wSrc α K S w z ∧
    (∀ t ∈ S, IsPeriodicSobolev 5 (w t) ∧ IsPeriodicSobolev 5 (z t) ∧
      ContDiff ℝ 3 (w t) ∧ ContDiff ℝ 3 (z t)) ∧
    (∀ k ≤ 3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (w p.1) p.2) (S ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (z p.1) p.2) (S ×ˢ univ)) ∧
    (∀ k ≤ 2, ∀ t ∈ S, ∀ x : ℝ,
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (w s) x)
        (iteratedDeriv k (symmF wSrc α K t (w t) (z t)) x) S t ∧
      HasDerivWithinAt (fun s ↦ iteratedDeriv k (z s) x)
        (iteratedDeriv k (symmG wSrc α K t (w t) (z t)) x) S t)

theorem isC3SymmEulerSolOn_def :
    IsC3SymmEulerSolOn = fun wSrc α K S w z ↦
      IsSymmEulerSolutionOn wSrc α K S w z ∧
      (∀ t ∈ S, IsPeriodicSobolev 5 (w t) ∧ IsPeriodicSobolev 5 (z t) ∧
        ContDiff ℝ 3 (w t) ∧ ContDiff ℝ 3 (z t)) ∧
      (∀ k ≤ 3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (w p.1) p.2) (S ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (z p.1) p.2) (S ×ˢ univ)) ∧
      (∀ k ≤ 2, ∀ t ∈ S, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (w s) x)
          (iteratedDeriv k (symmF wSrc α K t (w t) (z t)) x) S t ∧
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (z s) x)
          (iteratedDeriv k (symmG wSrc α K t (w t) (z t)) x) S t) := by rfl

@[simp, grind =] theorem isC3SymmEulerSolOn_iff (wSrc : ℝ → ℝ) (α K : ℝ) (S : Set ℝ)
    (w z : ℝ → ℝ → ℝ) : IsC3SymmEulerSolOn wSrc α K S w z ↔
      IsSymmEulerSolutionOn wSrc α K S w z ∧
      (∀ t ∈ S, IsPeriodicSobolev 5 (w t) ∧ IsPeriodicSobolev 5 (z t) ∧
        ContDiff ℝ 3 (w t) ∧ ContDiff ℝ 3 (z t)) ∧
      (∀ k ≤ 3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (w p.1) p.2) (S ×ˢ univ) ∧
        ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (z p.1) p.2) (S ×ˢ univ)) ∧
      (∀ k ≤ 2, ∀ t ∈ S, ∀ x : ℝ,
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (w s) x)
          (iteratedDeriv k (symmF wSrc α K t (w t) (z t)) x) S t ∧
        HasDerivWithinAt (fun s ↦ iteratedDeriv k (z s) x)
          (iteratedDeriv k (symmG wSrc α K t (w t) (z t)) x) S t) := by rfl

/-- Restriction of an `IsC3SymmEulerSolOn` solution to a smaller time subset. -/
theorem isC3SymmEulerSolOn_mono {wSrc : ℝ → ℝ} {α K : ℝ} {S S' : Set ℝ}
    {w z : ℝ → ℝ → ℝ} (hsol : IsC3SymmEulerSolOn wSrc α K S w z) (hsub : S' ⊆ S) :
    IsC3SymmEulerSolOn wSrc α K S' w z := by
  rw [isC3SymmEulerSolOn_iff] at hsol ⊢
  rcases hsol with ⟨hbase, hsob, hcont, hderiv⟩
  rw [isSymmEulerSolutionOn_iff] at hbase ⊢
  refine ⟨⟨fun t ht ↦ hbase.1 t (hsub ht), fun t ht x ↦
      ⟨(hbase.2 t (hsub ht) x).1.mono hsub, (hbase.2 t (hsub ht) x).2.mono hsub⟩⟩,
    fun t ht ↦ hsob t (hsub ht),
    fun k hk ↦ ⟨(hcont k hk).1.mono (prod_mono hsub Subset.rfl),
      (hcont k hk).2.mono (prod_mono hsub Subset.rfl)⟩,
    fun k hk t ht x ↦ ⟨(hderiv k hk t (hsub ht) x).1.mono hsub,
      (hderiv k hk t (hsub ht) x).2.mono hsub⟩⟩

/-! ### 2. Joint Continuity of `symmF`, `symmG`, and Uniqueness on `Icc a b` -/

theorem periodic_deriv_2pi {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  simpa [deriv_comp_add_const] using congr_fun (congr_arg deriv (funext hf)) x

theorem continuousOn_symmFG {wSrc : ℝ → ℝ} {α K : ℝ} (hK : K < 1) {S : Set ℝ}
    (hS_pos : ∀ s ∈ S, 0 < s) (hwSrc : ContinuousOn wSrc S) {w z : ℝ → ℝ → ℝ}
    (hw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ w p.1 p.2) (S ×ˢ univ))
    (hdw_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (w p.1) p.2) (S ×ˢ univ))
    (hdz_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (z p.1) p.2) (S ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ symmF wSrc α K p.1 (w p.1) (z p.1) p.2) (S ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ symmG wSrc α K p.1 (w p.1) (z p.1) p.2) (S ×ˢ univ) := by
  set U : Set (ℝ × ℝ) := S ×ˢ univ
  have ht_ne : ∀ p ∈ U, p.1 ≠ 0 := fun p hp ↦ (hS_pos p.1 hp.1).ne'
  have hrpow : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (-α)) U :=
    ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl (ht_ne p hp)
  have hwSrc_U : ContinuousOn (fun p : ℝ × ℝ ↦ wSrc p.1) U :=
    hwSrc.comp continuousOn_fst fun _ hp ↦ hp.1
  have hA := (contDiff_symmTransA hK (n := 1)).continuous.comp_continuousOn hw_cont
  have hB := (contDiff_symmCoupB hK (n := 1)).continuous.comp_continuousOn hw_cont
  have hD := (contDiff_symmDampNonlin (n := 1)).continuous.comp_continuousOn hw_cont
  have hRW := (contDiff_symmReactW hK (n := 1)).continuous.comp_continuousOn hw_cont
  have hRZ := (contDiff_symmReactZ hK (n := 1)).continuous.comp_continuousOn hw_cont
  refine ⟨?_, ?_⟩
  · simp only [symmF_apply, symmVelRhsWith_apply]
    exact ContinuousOn.add (ContinuousOn.sub
      (((continuousOn_const.div continuousOn_fst ht_ne).neg).mul (hw_cont.add hD))
      (hrpow.mul ((hA.mul hdw_cont).add (hB.mul hdz_cont))))
      ((continuousOn_const.mul hwSrc_U).mul hRW)
  · simp only [symmG_apply, symmDensRhsWith_apply]
    exact ContinuousOn.add
      (hrpow.neg.mul ((hB.mul hdw_cont).add (hA.mul hdz_cont)))
      ((continuousOn_const.mul hwSrc_U).mul hRZ)

private lemma eq_of_periodic_integral_sq_sub_eq_zero {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (hg_per : Function.Periodic g (2 * Real.pi))
    (hf_c : Continuous f) (hg_c : Continuous g)
    (hint0 : (∫ x in (0 : ℝ)..(2 * Real.pi), (f x - g x) ^ 2) = 0) : f = g := by
  have hcsq : Continuous (fun y ↦ (f y - g y) ^ 2) := (hf_c.sub hg_c).pow 2
  have hon : EqOn (fun y ↦ (f y - g y) ^ 2) 0 (Icc 0 (2 * Real.pi)) :=
    Measure.eqOn_Icc_of_ae_eq (μ := volume) Real.two_pi_pos.ne
      (by simpa only [Measure.restrict_congr_set Ioc_ae_eq_Icc] using
        (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae Real.two_pi_pos.le
          (ae_of_all _ fun _ ↦ sq_nonneg _) (hcsq.intervalIntegrable _ _)).mp hint0)
      hcsq.continuousOn continuousOn_const
  ext x
  have hper : Function.Periodic (fun y ↦ f y - g y) (2 * Real.pi) := fun y ↦ by
    change f (y + 2 * Real.pi) - g (y + 2 * Real.pi) = f y - g y; rw [hf_per y, hg_per y]
  obtain ⟨y, hy1, hy2⟩ := hper.exists_mem_Ico₀ Real.two_pi_pos x
  have hsq0 := hon (Ico_subset_Icc_self hy1)
  rw [Pi.zero_apply, sq_eq_zero_iff] at hsq0
  exact sub_eq_zero.mp (hy2.trans hsq0)

/-- Uniqueness of `IsC3SymmEulerSolOn` solutions on `Icc a b` (`1 ≤ a ≤ b`). -/
theorem symm_uniqueness_on_Icc {wSrc : ℝ → ℝ} {α K a b : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hK₀ : 0 < K) (hK₁ : K < 1 / 3)
    (ha : 1 ≤ a) (_hab : a ≤ b) (hwSrc_c : ContinuousOn wSrc (Ici 1))
    (hwSrc : ∀ t ≥ 1, |wSrc t| ≤ t ^ (-α)) {w₁ z₁ w₂ z₂ : ℝ → ℝ → ℝ}
    (hsol₁ : IsC3SymmEulerSolOn wSrc α K (Icc a b) w₁ z₁)
    (hsol₂ : IsC3SymmEulerSolOn wSrc α K (Icc a b) w₂ z₂)
    (hw_init : w₁ a = w₂ a) (hz_init : z₁ a = z₂ a) :
    ∀ t ∈ Icc a b, w₁ t = w₂ t ∧ z₁ t = z₂ t := by
  have hKlt : K < 1 := by linarith
  obtain ⟨C_diff, _, hdiff⟩ := symm_l2_diff_inner_bound hα₀ hα₁ hK₀ hK₁
  have hS_pos : ∀ s ∈ Icc a b, 0 < s := fun s hs ↦ by linarith [ha, hs.1]
  have hwSrc_ab : ContinuousOn wSrc (Icc a b) := hwSrc_c.mono fun s hs ↦ ha.trans hs.1
  rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol₁ with ⟨hb₁, hs₁, hc₁, _⟩
  rcases (isC3SymmEulerSolOn_iff _ _ _ _ _ _).mp hsol₂ with ⟨hb₂, hs₂, hc₂, _⟩
  rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hb₁ with ⟨hper₁, heq₁⟩
  rcases (isSymmEulerSolutionOn_iff _ _ _ _ _ _).mp hb₂ with ⟨hper₂, heq₂⟩
  have hc_sub : ∀ (φ : ℝ → ℝ → ℝ),
      (∀ k ≤ 3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (φ p.1) p.2) (Icc a b ×ˢ univ)) →
      ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Icc a b ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (φ p.1) p.2) (Icc a b ×ˢ univ) := fun φ hφ ↦
    ⟨by simpa only [iteratedDeriv_zero] using hφ 0 (by norm_num),
     by simpa only [iteratedDeriv_one] using hφ 1 (by norm_num)⟩
  obtain ⟨hw1_c, hdw1_c⟩ := hc_sub w₁ (fun k hk ↦ (hc₁ k hk).1)
  obtain ⟨hz1_c, hdz1_c⟩ := hc_sub z₁ (fun k hk ↦ (hc₁ k hk).2)
  obtain ⟨hw2_c, hdw2_c⟩ := hc_sub w₂ (fun k hk ↦ (hc₂ k hk).1)
  obtain ⟨hz2_c, hdz2_c⟩ := hc_sub z₂ (fun k hk ↦ (hc₂ k hk).2)
  obtain ⟨hF1_c, hG1_c⟩ := continuousOn_symmFG (α := α) hKlt hS_pos hwSrc_ab hw1_c hdw1_c hdz1_c
  obtain ⟨hF2_c, hG2_c⟩ := continuousOn_symmFG (α := α) hKlt hS_pos hwSrc_ab hw2_c hdw2_c hdz2_c
  have hsub_prod : Icc a b ×ˢ Icc (0 : ℝ) (2 * Real.pi) ⊆ Icc a b ×ˢ univ :=
    prod_mono Subset.rfl (subset_univ _)
  obtain ⟨B1, hB1⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hdw1_c.mono hsub_prod)
  obtain ⟨B2, hB2⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hdw2_c.mono hsub_prod)
  obtain ⟨B3, hB3⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hdz1_c.mono hsub_prod)
  obtain ⟨B4, hB4⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hdz2_c.mono hsub_prod)
  set M : ℝ := max (max B1 B2) (max (max B3 B4) 0)
  have hM_nn : 0 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM_bd : ∀ t ∈ Icc a b, ∀ x, |deriv (w₁ t) x| ≤ M ∧ |deriv (w₂ t) x| ≤ M ∧
      |deriv (z₁ t) x| ≤ M ∧ |deriv (z₂ t) x| ≤ M := by
    have hper_bd : ∀ {g : ℝ → ℝ}, Function.Periodic g (2 * Real.pi) →
        ∀ {B : ℝ}, (∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), ‖g x‖ ≤ B) → B ≤ M → ∀ x, |g x| ≤ M := by
      intro g hg B hB hBM x
      obtain ⟨y, hy1, hy2⟩ := hg.exists_mem_Ico₀ Real.two_pi_pos x
      rw [hy2, ← Real.norm_eq_abs]
      exact (hB y (Ico_subset_Icc_self hy1)).trans hBM
    have h1M : B1 ≤ M := (le_max_left B1 B2).trans (le_max_left _ _)
    have h2M : B2 ≤ M := (le_max_right B1 B2).trans (le_max_left _ _)
    have h3M : B3 ≤ M := ((le_max_left B3 B4).trans (le_max_left _ _)).trans (le_max_right _ _)
    have h4M : B4 ≤ M := ((le_max_right B3 B4).trans (le_max_left _ _)).trans (le_max_right _ _)
    intro t ht x
    exact ⟨hper_bd (periodic_deriv_2pi (hper₁ t ht).1) (fun y hy ↦ hB1 (t, y) ⟨ht, hy⟩) h1M x,
      hper_bd (periodic_deriv_2pi (hper₂ t ht).1) (fun y hy ↦ hB2 (t, y) ⟨ht, hy⟩) h2M x,
      hper_bd (periodic_deriv_2pi (hper₁ t ht).2) (fun y hy ↦ hB3 (t, y) ⟨ht, hy⟩) h3M x,
      hper_bd (periodic_deriv_2pi (hper₂ t ht).2) (fun y hy ↦ hB4 (t, y) ⟨ht, hy⟩) h4M x⟩
  let dw : ℝ → ℝ → ℝ := fun t x ↦ w₁ t x - w₂ t x
  let dz : ℝ → ℝ → ℝ := fun t x ↦ z₁ t x - z₂ t x
  let Ew : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), dw t x ^ 2
  let Ez : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), dz t x ^ 2
  have hEw_d : ∀ t ∈ Icc a b, HasDerivWithinAt Ew
      (∫ x in (0 : ℝ)..(2 * Real.pi), 2 * dw t x *
        (symmF wSrc α K t (w₁ t) (z₁ t) x - symmF wSrc α K t (w₂ t) (z₂ t) x))
      (Icc a b) t := fun t ht ↦ by
    have hF'_c : ContinuousOn (Function.uncurry fun s x : ℝ ↦
        (2 : ℝ) * dw s x *
          (symmF wSrc α K s (w₁ s) (z₁ s) x -
           symmF wSrc α K s (w₂ s) (z₂ s) x)) (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
      ((continuousOn_const.mul (hw1_c.sub hw2_c)).mul (hF1_c.sub hF2_c)).mono hsub_prod
    refine hasDerivWithinAt_integral_two_pi (convex_Icc a b) ht
      (fun s hs ↦ ((hs₁ s hs).2.2.1.continuous.sub
        (hs₂ s hs).2.2.1.continuous).pow 2 |>.continuousOn)
      (fun s hs x _ ↦ ?_) hF'_c
    have h1 : HasDerivWithinAt (fun r ↦ w₁ r x)
        (symmF wSrc α K s (w₁ s) (z₁ s) x) (Icc a b) s := by
      simpa only [symmF_apply] using (heq₁ s hs x).1
    have h2 : HasDerivWithinAt (fun r ↦ w₂ r x)
        (symmF wSrc α K s (w₂ s) (z₂ s) x) (Icc a b) s := by
      simpa only [symmF_apply] using (heq₂ s hs x).1
    exact ((h1.sub h2).pow 2).congr_deriv (by
      change 2 * (w₁ s x - w₂ s x) ^ (2 - 1) *
          (symmF wSrc α K s (w₁ s) (z₁ s) x - symmF wSrc α K s (w₂ s) (z₂ s) x) =
        2 * dw s x * (symmF wSrc α K s (w₁ s) (z₁ s) x - symmF wSrc α K s (w₂ s) (z₂ s) x)
      simp only [dw]; ring)
  have hEz_d : ∀ t ∈ Icc a b, HasDerivWithinAt Ez
      (∫ x in (0 : ℝ)..(2 * Real.pi), 2 * dz t x *
        (symmG wSrc α K t (w₁ t) (z₁ t) x - symmG wSrc α K t (w₂ t) (z₂ t) x))
      (Icc a b) t := fun t ht ↦ by
    have hG'_c : ContinuousOn (Function.uncurry fun s x : ℝ ↦
        (2 : ℝ) * dz s x *
          (symmG wSrc α K s (w₁ s) (z₁ s) x -
           symmG wSrc α K s (w₂ s) (z₂ s) x)) (Icc a b ×ˢ Icc 0 (2 * Real.pi)) :=
      ((continuousOn_const.mul (hz1_c.sub hz2_c)).mul (hG1_c.sub hG2_c)).mono hsub_prod
    refine hasDerivWithinAt_integral_two_pi (convex_Icc a b) ht
      (fun s hs ↦ ((hs₁ s hs).2.2.2.continuous.sub
        (hs₂ s hs).2.2.2.continuous).pow 2 |>.continuousOn)
      (fun s hs x _ ↦ ?_) hG'_c
    have h1 : HasDerivWithinAt (fun r ↦ z₁ r x)
        (symmG wSrc α K s (w₁ s) (z₁ s) x) (Icc a b) s := by
      simpa only [symmG_apply] using (heq₁ s hs x).2
    have h2 : HasDerivWithinAt (fun r ↦ z₂ r x)
        (symmG wSrc α K s (w₂ s) (z₂ s) x) (Icc a b) s := by
      simpa only [symmG_apply] using (heq₂ s hs x).2
    exact ((h1.sub h2).pow 2).congr_deriv (by
      change 2 * (z₁ s x - z₂ s x) ^ (2 - 1) *
          (symmG wSrc α K s (w₁ s) (z₁ s) x - symmG wSrc α K s (w₂ s) (z₂ s) x) =
        2 * dz s x * (symmG wSrc α K s (w₁ s) (z₁ s) x - symmG wSrc α K s (w₂ s) (z₂ s) x)
      simp only [dz]; ring)
  have hgron := gronwall_hasDerivWithinAt_Icc (a := a) (b := b) (K := 2 * (C_diff * (1 + M)))
    (E := fun t ↦ Ew t + Ez t)
    (fun t ht ↦ (hEw_d t ht).add (hEz_d t ht))
    (fun t ht ↦ by
      have hw1_2 : ContDiff ℝ 2 (w₁ t) := (hs₁ t ht).2.2.1.of_le (by norm_num)
      have hz1_2 : ContDiff ℝ 2 (z₁ t) := (hs₁ t ht).2.2.2.of_le (by norm_num)
      have hw2_2 : ContDiff ℝ 2 (w₂ t) := (hs₂ t ht).2.2.1.of_le (by norm_num)
      have hz2_2 : ContDiff ℝ 2 (z₂ t) := (hs₂ t ht).2.2.2.of_le (by norm_num)
      have hF_c1 := (contDiff_symmF 1 wSrc α hKlt t hw1_2 hz1_2).continuous
      have hF_c2 := (contDiff_symmF 1 wSrc α hKlt t hw2_2 hz2_2).continuous
      have hG_c1 := (contDiff_symmG 1 wSrc α hKlt t hw1_2 hz1_2).continuous
      have hG_c2 := (contDiff_symmG 1 wSrc α hKlt t hw2_2 hz2_2).continuous
      have hi1 : IntervalIntegrable (fun x ↦ 2 * dw t x *
          (symmF wSrc α K t (w₁ t) (z₁ t) x - symmF wSrc α K t (w₂ t) (z₂ t) x))
          volume 0 (2 * Real.pi) :=
        ((continuous_const.mul (hw1_2.continuous.sub hw2_2.continuous)).mul
          (hF_c1.sub hF_c2)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x ↦ 2 * dz t x *
          (symmG wSrc α K t (w₁ t) (z₁ t) x - symmG wSrc α K t (w₂ t) (z₂ t) x))
          volume 0 (2 * Real.pi) :=
        ((continuous_const.mul (hz1_2.continuous.sub hz2_2.continuous)).mul
          (hG_c1.sub hG_c2)).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add hi1 hi2,
        show (fun x ↦ 2 * dw t x *
            (symmF wSrc α K t (w₁ t) (z₁ t) x - symmF wSrc α K t (w₂ t) (z₂ t) x) +
          2 * dz t x *
            (symmG wSrc α K t (w₁ t) (z₁ t) x - symmG wSrc α K t (w₂ t) (z₂ t) x)) =
          fun x ↦ 2 * (dw t x * (symmF wSrc α K t (w₁ t) (z₁ t) x -
            symmF wSrc α K t (w₂ t) (z₂ t) x) + dz t x * (symmG wSrc α K t (w₁ t) (z₁ t) x -
            symmG wSrc α K t (w₂ t) (z₂ t) x)) by ext x; ring,
        intervalIntegral.integral_const_mul]
      have hbd := hdiff (ha.trans ht.1) (hwSrc t (ha.trans ht.1)) hM_nn
        (hper₁ t ht).1 (hper₁ t ht).2 (hper₂ t ht).1 (hper₂ t ht).2
        hw1_2 hz1_2 hw2_2 hz2_2 (hM_bd t ht)
      change 2 * _ ≤ 2 * (C_diff * (1 + M)) * (Ew t + Ez t)
      linarith)
  intro t ht
  have hE0 : Ew a + Ez a = 0 := by simp [Ew, Ez, dw, dz, hw_init, hz_init]
  have hle0 := hgron t ht
  rw [hE0, zero_mul] at hle0
  have hEw_nn : 0 ≤ Ew t :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hEz_nn : 0 ≤ Ez t :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  exact ⟨eq_of_periodic_integral_sq_sub_eq_zero (hper₁ t ht).1 (hper₂ t ht).1
      (hs₁ t ht).2.2.1.continuous (hs₂ t ht).2.2.1.continuous (by dsimp [Ew, dw] at *; linarith),
    eq_of_periodic_integral_sq_sub_eq_zero (hper₁ t ht).2 (hper₂ t ht).2
      (hs₁ t ht).2.2.2.continuous (hs₂ t ht).2.2.2.continuous (by dsimp [Ez, dz] at *; linarith)⟩

/-! ### 3. Fourier Projection Bounds and Jet Continuity Helpers -/

private lemma intervalIntegral_sq_sub_local {a b : ℝ} {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Continuous v) :
    (∫ x in a..b, (u x - v x) ^ 2) = (∫ x in a..b, u x ^ 2) -
      2 * (∫ x in a..b, u x * v x) + ∫ x in a..b, v x ^ 2 := by
  have h1 : IntervalIntegrable (fun x ↦ u x ^ 2) volume a b := (hu.pow 2).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun x ↦ 2 * (u x * v x)) volume a b :=
    ((hu.mul hv).const_mul 2).intervalIntegrable _ _
  have h3 : IntervalIntegrable (fun x ↦ v x ^ 2) volume a b := (hv.pow 2).intervalIntegrable _ _
  rw [show (fun x ↦ (u x - v x) ^ 2) = fun x ↦ (u x ^ 2 - 2 * (u x * v x)) + v x ^ 2 by
      ext x; ring,
    intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul]

theorem tendsto_trigProj_l2 {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun N : ℕ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), (trigProj N f x - f x) ^ 2)
      atTop (nhds 0) := by
  have hrew : (fun N : ℕ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), (trigProj N f x - f x) ^ 2) =
      fun N ↦ (∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2) -
        ∑ m ∈ Finset.range (2 * N + 1), trigCoeff f m ^ 2 := by
    ext N
    rw [intervalIntegral_sq_sub_local (contDiff_trigProj N f).continuous hf]
    have horth := integral_trigProj_mul_trigEval N hf (trigCoeffVec N f)
    rw [trigEval_trigCoeffVec_eq_trigProj] at horth
    have horth' : (∫ x in (0 : ℝ)..(2 * Real.pi), trigProj N f x * f x) =
        ∑ m ∈ Finset.range (2 * N + 1), trigCoeff f m ^ 2 := by
      rw [show (∫ x in (0 : ℝ)..(2 * Real.pi), trigProj N f x * f x) =
          ∫ x in (0 : ℝ)..(2 * Real.pi), f x * trigProj N f x from
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, ← horth,
        show (fun x ↦ trigProj N f x * trigProj N f x) = fun x ↦ trigProj N f x ^ 2 from
          funext fun x ↦ (sq _).symm,
        integral_sq_trigProj]
    rw [horth', integral_sq_trigProj]; ring
  rw [hrew]
  have hsub : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩
  have ht := (tendsto_const_nhds (x := ∫ x in (0 : ℝ)..(2 * Real.pi), f x ^ 2)).sub
    ((hasSum_sq_trigCoeff hf).tendsto_sum_nat.comp hsub)
  rw [sub_self] at ht
  exact ht

theorem integral_sq_sub_trigProj_le {N : ℕ} (hN : 1 ≤ N) {F : ℝ → ℝ}
    (hF_per : Function.Periodic F (2 * Real.pi)) (hF : ContDiff ℝ 1 F) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), (F x - trigProj N F x) ^ 2) ≤
      (1 / ((N : ℝ) ^ 2)) * periodicHmSq 1 F := by
  have hF_sob := isPeriodicSobolev_of_contDiff 1 hF_per hF
  have hsub : Tendsto (fun L : ℕ ↦ 2 * (N + L) + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ _ ↦ by omega⟩
  have hlim : Tendsto (fun L : ℕ ↦
      (∑ m ∈ Finset.range (2 * (N + L) + 1), trigCoeff F m ^ 2) -
        ∑ m ∈ Finset.range (2 * N + 1), trigCoeff F m ^ 2)
      atTop (nhds (∫ x in (0 : ℝ)..(2 * Real.pi), (F x - trigProj N F x) ^ 2)) := by
    have heq : (∫ x in (0 : ℝ)..(2 * Real.pi), (F x - trigProj N F x) ^ 2) =
        (∫ x in (0 : ℝ)..(2 * Real.pi), F x ^ 2) -
          ∑ m ∈ Finset.range (2 * N + 1), trigCoeff F m ^ 2 := by
      rw [intervalIntegral_sq_sub_local hF.continuous (contDiff_trigProj N F).continuous]
      have horth := integral_trigProj_mul_trigEval N hF.continuous (trigCoeffVec N F)
      rw [trigEval_trigCoeffVec_eq_trigProj] at horth
      have horth' : (∫ x in (0 : ℝ)..(2 * Real.pi), F x * trigProj N F x) =
          ∑ m ∈ Finset.range (2 * N + 1), trigCoeff F m ^ 2 := by
        rw [← horth, show (fun x ↦ trigProj N F x * trigProj N F x) =
          fun x ↦ trigProj N F x ^ 2 from
          funext fun x ↦ (sq _).symm, integral_sq_trigProj]
      rw [horth', integral_sq_trigProj]; ring
    rw [heq]
    exact ((hasSum_sq_trigCoeff hF.continuous).tendsto_sum_nat.comp hsub).sub_const _
  refine le_of_tendsto hlim (Eventually.of_forall fun L ↦ ?_)
  have hsp : Finset.range (2 * (N + L) + 1) =
      Finset.range (2 * N + 1) ∪ Finset.Ico (2 * N + 1) (2 * (N + L) + 1) := by
    ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  rw [hsp, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega), add_sub_cancel_left]
  set s := Finset.Ico (2 * N + 1) (2 * (N + L) + 1)
  have hterm : ∀ m ∈ s, trigCoeff F m ^ 2 ≤
      (1 / ((N : ℝ) ^ 2)) * (periodicSobolevWeight 1 m * trigCoeff F m ^ 2) := fun m hm ↦ by
    rw [Finset.mem_Ico] at hm
    have hm_freq : (N : ℝ) ≤ (trigFreq m : ℝ) :=
      Nat.cast_le.mpr (by rw [trigFreq_apply]; omega)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN_sq : (N : ℝ) ^ 2 ≤ periodicSobolevWeight 1 m := by
      rw [periodicSobolevWeight_apply]
      have h1 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 * 1) :=
        pow_le_pow_right₀ hN1 (by norm_num : 2 ≤ 2 * 1)
      have h2 : (N : ℝ) ^ (2 * 1) ≤ (trigFreq m : ℝ) ^ (2 * 1) :=
        pow_le_pow_left₀ (by positivity) hm_freq (2 * 1)
      linarith
    have hinv : (1 / ((N : ℝ) ^ 2)) * periodicSobolevWeight 1 m ≥ 1 := by
      rw [one_div_mul_eq_div, ge_iff_le, le_div_iff₀ (by positivity)]
      linarith
    nlinarith [sq_nonneg (trigCoeff F m)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum, periodicHmSq_apply]
  exact mul_le_mul_of_nonneg_left
    ((isPeriodicSobolev_iff 1 F).mp hF_sob |>.2.2.sum_le_tsum s fun m _ ↦ by
      rw [periodicSobolevWeight_apply]; positivity) (by positivity)

theorem abs_integral_mul_sub_trigProj_le {N : ℕ} (hN : 1 ≤ N) {P F : ℝ → ℝ}
    (hP : Continuous P) (hF_per : Function.Periodic F (2 * Real.pi)) (hF : ContDiff ℝ 1 F) :
    |∫ x in (0 : ℝ)..(2 * Real.pi), P x * (F x - trigProj N F x)| ≤
      Real.sqrt (∫ x in (0 : ℝ)..(2 * Real.pi), P x ^ 2) *
        Real.sqrt ((1 / ((N : ℝ) ^ 2)) * periodicHmSq 1 F) := by
  have hcs := abs_integral_mul_le_periodicL2Norm hP
    (hF.continuous.sub (contDiff_trigProj N F).continuous)
  rw [periodicL2Norm_apply, periodicL2Norm_apply, periodicL2Sq_apply, periodicL2Sq_apply] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (integral_sq_sub_trigProj_le hN hF_per hF)) (Real.sqrt_nonneg _))

private lemma continuousOn_coord {N : ℕ} {S : Set ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1))} (hc : ContinuousOn c S) (i : Fin (2 * N + 1)) :
    ContinuousOn (fun s ↦ c s i) S := by
  let e : EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] (Fin (2 * N + 1) → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (2 * N + 1) ↦ ℝ)).toContinuousLinearMap
  let pr : EuclideanSpace ℝ (Fin (2 * N + 1)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * N + 1) ↦ ℝ) i).comp e
  exact pr.continuous.comp_continuousOn hc

theorem continuousOn_iteratedDeriv_trigEval {N : ℕ} {S : Set ℝ}
    {c : ℝ → EuclideanSpace ℝ (Fin (2 * N + 1))} (hc : ContinuousOn c S) (k : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (trigEval N (c p.1)) p.2) (S ×ˢ univ) := by
  have hrew : (fun p : ℝ × ℝ ↦ iteratedDeriv k (trigEval N (c p.1)) p.2) =
      fun p ↦ ∑ i : Fin (2 * N + 1), c p.1 i * iteratedDeriv k (trigMode i.1) p.2 := by
    ext p; rw [trigEval_def]
    exact (iteratedDeriv_fun_sum (I := Finset.univ) (𝕜 := ℝ) (x := p.2) (n := k)
      (f := fun i y ↦ c p.1 i * trigMode i.1 y) fun i _ ↦
        (contDiff_const.mul ((contDiff_trigMode i.1).of_le le_top)).contDiffAt).trans
      (Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_const_mul_field _ _)
  rw [hrew]
  refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
  exact ((continuousOn_coord hc i).comp continuousOn_fst fun _ (hp : _ ∈ S ×ˢ univ) ↦ hp.1).mul
    ((((contDiff_trigMode i.1).of_le le_top).continuous_iteratedDeriv' k).comp
      continuous_snd).continuousOn

private lemma continuousOn_trigCoeff_Icc {a b : ℝ} {G : ℝ → ℝ → ℝ}
    (hG_c : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc a b ×ˢ univ)) (i : ℕ) :
    ContinuousOn (fun r ↦ trigCoeff (G r) i) (Icc a b) := by
  have hp : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc a b ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    hG_c.mono (prod_mono Subset.rfl (subset_univ _))
  have hu := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hp)
  rw [Metric.continuousOn_iff]; intro r₀ hr₀ ε hε
  have hden : 0 < 2 * Real.pi + 1 := by linarith [Real.two_pi_pos]
  obtain ⟨δ, hδ_pos, hδ⟩ := hu (ε / (2 * Real.pi + 1)) (div_pos hε hden)
  refine ⟨δ, hδ_pos, fun r hr hdist ↦ ?_⟩
  rw [Real.dist_eq, trigCoeff_apply, trigCoeff_apply]
  have hi_r : IntervalIntegrable (fun x ↦ G r x * trigMode i x) volume 0 (2 * Real.pi) :=
    ((hG_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y _ ↦ ⟨hr, trivial⟩).mul
      (contDiff_trigMode i).continuous.continuousOn).intervalIntegrable_of_Icc
      Real.two_pi_pos.le
  have hi_r₀ : IntervalIntegrable (fun x ↦ G r₀ x * trigMode i x) volume 0 (2 * Real.pi) :=
    ((hG_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun y _ ↦ ⟨hr₀, trivial⟩).mul
      (contDiff_trigMode i).continuous.continuousOn).intervalIntegrable_of_Icc
      Real.two_pi_pos.le
  rw [← intervalIntegral.integral_sub hi_r hi_r₀]
  refine ((intervalIntegral.abs_integral_le_integral_abs Real.two_pi_pos.le).trans
    (intervalIntegral.integral_mono_on Real.two_pi_pos.le
      (g := fun _ ↦ ε / (2 * Real.pi + 1)) ((hi_r.sub hi_r₀).abs)
      (continuous_const.intervalIntegrable _ _) fun y hy ↦ ?_)).trans_lt ?_
  · rw [← sub_mul, abs_mul]
    have hmode : |trigMode i y| ≤ 1 := by
      have hpi : 1 ≤ Real.sqrt Real.pi := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
      have h2pi : 1 ≤ Real.sqrt (2 * Real.pi) :=
        Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
      rw [trigMode_apply]; split_ifs
      · rw [abs_of_pos (by positivity)]; exact div_le_one_of_le₀ h2pi (by positivity)
      · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
        exact div_le_one_of_le₀ ((Real.abs_cos_le_one _).trans hpi) (by positivity)
      · rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos)]
        exact div_le_one_of_le₀ ((Real.abs_sin_le_one _).trans hpi) (by positivity)
    exact (mul_le_of_le_one_right (abs_nonneg _) hmode).trans
      (Real.dist_eq _ _ ▸ hδ (r, y) ⟨hr, hy⟩ (r₀, y) ⟨hr₀, hy⟩
        (by simpa [Prod.dist_eq] using hdist)).le
  · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact (mul_lt_mul_of_pos_right (by linarith) (div_pos hε hden)).trans_eq
      (mul_div_cancel₀ ε hden.ne')

theorem continuousOn_iteratedDeriv_trigProj_Icc {a b : ℝ} (N k : ℕ) {G : ℝ → ℝ → ℝ}
    (hG_c : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Icc a b ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (trigProj N (G p.1)) p.2) (Icc a b ×ˢ univ) := by
  have hrew : (fun p : ℝ × ℝ ↦ iteratedDeriv k (trigProj N (G p.1)) p.2) =
      fun p ↦ ∑ i ∈ Finset.range (2 * N +
        1), trigCoeff (G p.1) i * iteratedDeriv k (trigMode i) p.2 := by
    ext p; rw [trigProj_def]
    exact (iteratedDeriv_fun_sum (I := Finset.range (2 * N + 1)) (𝕜 := ℝ) (x := p.2) (n := k)
      (f := fun i y ↦ trigCoeff (G p.1) i * trigMode i y) fun i _ ↦
        (contDiff_const.mul ((contDiff_trigMode i).of_le le_top)).contDiffAt).trans
      (Finset.sum_congr rfl fun i _ ↦ iteratedDeriv_const_mul_field _ _)
  rw [hrew]
  exact continuousOn_finsetSum _ fun i _ ↦
    ((continuousOn_trigCoeff_Icc hG_c i).comp continuousOn_fst
      fun _ (hp : _ ∈ Icc a b ×ˢ univ) ↦ hp.1).mul
      ((((contDiff_trigMode i).of_le le_top).continuous_iteratedDeriv' k).comp
        continuous_snd).continuousOn

theorem abs_iteratedDeriv_trigProj_sub_le_of_hm3 {F : ℝ → ℝ}
    (hF_per : Function.Periodic F (2 * Real.pi)) (hF : ContDiff ℝ 3 F)
    {k N : ℕ} (hk : k ≤ 2) (hN : 1 ≤ N) (x : ℝ) :
    |iteratedDeriv k (trigProj N F) x - iteratedDeriv k F x| ≤
      6 * Real.sqrt ((1 / (N : ℝ)) * periodicHmSq 3 F) := by
  have hk1_le3 : k + 1 ≤ 3 := by omega
  have hk13 : 1 + k ≤ 3 := by omega
  have hFk : ContDiff ℝ k F := hF.of_le (by exact_mod_cast (by omega : k ≤ 3))
  have hFk1 : ContDiff ℝ (k + 1 : ℕ) F := hF.of_le (by exact_mod_cast hk1_le3)
  have hgk : ContDiff ℝ 1 (iteratedDeriv k F) := by
    simpa only [Nat.cast_one] using
      contDiff_iteratedDeriv_of_add_le (m := 1) (k := k) hk13 hF
  have hper_k := periodic_iteratedDeriv_two_pi k hF_per
  let u : ℝ → ℝ := fun y ↦ trigProj N (iteratedDeriv k F) y - iteratedDeriv k F y
  have hu_per : Function.Periodic u (2 * Real.pi) := fun y ↦ by
    simp only [u, periodic_trigProj N _ y, hper_k y]
  have hu_reg : ContDiff ℝ 1 u := ((contDiff_trigProj N _).of_le le_top).sub hgk
  have hcomm_d : deriv u =
      fun y ↦ trigProj N (iteratedDeriv (k + 1) F) y - iteratedDeriv (k + 1) F y := by
    ext y
    have hd1 : HasDerivAt (trigProj N (iteratedDeriv k F))
        (trigProj N (iteratedDeriv (k + 1) F) y) y := by
      have hdr := deriv_trigProj N hper_k hgk
      rw [← iteratedDeriv_succ] at hdr
      rw [← hdr]
      exact (((contDiff_trigProj N _).of_le le_top).differentiable_one y).hasDerivAt
    exact (hd1.sub (by rw [iteratedDeriv_succ]; exact (hgk.differentiable_one y).hasDerivAt)).deriv
  set A : ℝ := ∫ y in (0 : ℝ)..(2 * Real.pi), u y ^ 2
  set B : ℝ := ∫ y in (0 : ℝ)..(2 * Real.pi), deriv u y ^ 2
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ sq_nonneg _
  have h_hm1_k : periodicHmSq 1 (iteratedDeriv k F) ≤ 2 * periodicHmSq 3 F := by
    rw [periodicHmSq_eq_of_contDiff 1 hper_k hgk, iteratedDeriv_one, ← iteratedDeriv_succ]
    linarith [integral_sq_iteratedDeriv_le_periodicHmSq (by omega : k ≤ 3) hF_per hF,
      integral_sq_iteratedDeriv_le_periodicHmSq hk1_le3 hF_per hF]
  have hA_bd : A ≤ (1 / ((N : ℝ) ^ 2)) * (2 * periodicHmSq 3 F) := by
    have h0 := (integral_sq_sub_trigProj_le hN hper_k hgk).trans
      (mul_le_mul_of_nonneg_left h_hm1_k (by positivity))
    refine h0.trans_eq' (intervalIntegral.integral_congr fun y _ ↦ ?_)
    dsimp only [u]; ring
  have hB_bd : B ≤ 2 * periodicHmSq 3 F := by
    have hFk1_c : Continuous (iteratedDeriv (k + 1) F) := hFk1.continuous_iteratedDeriv' (k + 1)
    have hproj_le : (∫ y in (0 : ℝ)..(2 * Real.pi),
        (trigProj N (iteratedDeriv (k + 1) F) y - iteratedDeriv (k + 1) F y) ^ 2) ≤
        ∫ y in (0 : ℝ)..(2 * Real.pi), iteratedDeriv (k + 1) F y ^ 2 := by
      rw [intervalIntegral_sq_sub_local (contDiff_trigProj N _).continuous hFk1_c]
      have horth := integral_trigProj_mul_trigEval N hFk1_c (trigCoeffVec N (iteratedDeriv (k +
        1) F))
      rw [trigEval_trigCoeffVec_eq_trigProj] at horth
      have horth' : (∫ y in (0 : ℝ)..(2 * Real.pi),
          trigProj N (iteratedDeriv (k + 1) F) y * iteratedDeriv (k + 1) F y) =
          ∫ y in (0 : ℝ)..(2 * Real.pi), trigProj N (iteratedDeriv (k + 1) F) y ^ 2 := by
        rw [show (∫ y in (0 : ℝ)..(2 * Real.pi),
              trigProj N (iteratedDeriv (k + 1) F) y * iteratedDeriv (k + 1) F y) =
            ∫ y in (0 : ℝ)..(2 * Real.pi),
              iteratedDeriv (k + 1) F y * trigProj N (iteratedDeriv (k + 1) F) y from
          intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _, ← horth]
        exact intervalIntegral.integral_congr fun y _ ↦ (sq _).symm
      rw [horth']
      linarith [intervalIntegral.integral_nonneg (μ := volume) Real.two_pi_pos.le
        fun y _ ↦ sq_nonneg (trigProj N (iteratedDeriv (k + 1) F) y)]
    have hB_eq : B = ∫ y in (0 : ℝ)..(2 * Real.pi),
        (trigProj N (iteratedDeriv (k + 1) F) y - iteratedDeriv (k + 1) F y) ^ 2 := by
      dsimp only [B]; rw [hcomm_d]
    rw [hB_eq]
    linarith [integral_sq_iteratedDeriv_le_periodicHmSq hk1_le3 hF_per hF, zero_le_periodicHmSq 3 F]
  have hcs : (∫ s in (0 : ℝ)..(2 * Real.pi), |u s| * |deriv u s|) ≤
      Real.sqrt A * Real.sqrt B := by
    have h1 := abs_integral_mul_le_periodicL2Norm hu_reg.continuous.abs
      (hu_reg.continuous_deriv le_rfl).abs
    have hpos : 0 ≤ ∫ s in (0 : ℝ)..(2 * Real.pi), |u s| * |deriv u s| :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun _ _ ↦ by positivity
    rw [abs_of_nonneg hpos, periodicL2Norm_apply, periodicL2Norm_apply,
      periodicL2Sq_apply, periodicL2Sq_apply] at h1
    simpa only [sq_abs] using h1
  have hpt : ∀ y ∈ Icc x (x + 2 * Real.pi),
      u x ^ 2 ≤ u y ^ 2 + 2 * (Real.sqrt A * Real.sqrt B) := fun y hy ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := x) (b := y)
      (f := fun s ↦ u s ^ 2) (f' := fun s ↦ 2 * u s * deriv u s)
      (fun s _ ↦ ((hu_reg.differentiable_one s).hasDerivAt.pow 2).congr_deriv (by norm_num))
      (((continuous_const.mul hu_reg.continuous).mul
        (hu_reg.continuous_deriv le_rfl)).intervalIntegrable _ _)
    have hic : Continuous (fun s ↦ 2 * |u s| * |deriv u s|) :=
      (continuous_const.mul hu_reg.continuous.abs).mul (hu_reg.continuous_deriv le_rfl).abs
    have hsub_le : |u y ^ 2 - u x ^ 2| ≤ ∫ s in x..(x + 2 * Real.pi), 2 * |u s| * |deriv u s| := by
      rw [← hftc]
      have h1 : |∫ s in x..y, 2 * u s * deriv u s| ≤ ∫ s in x..y, |2 * u s * deriv u s| :=
        intervalIntegral.abs_integral_le_integral_abs (μ := volume) hy.1
      have h2 : (∫ s in x..y, |2 * u s * deriv u s|) ≤ ∫ s in x..y, 2 * |u s| * |deriv u s| :=
        intervalIntegral.integral_mono_on (μ := volume) hy.1
          (((continuous_const.mul hu_reg.continuous).mul
            (hu_reg.continuous_deriv le_rfl)).abs.intervalIntegrable _ _)
          (hic.intervalIntegrable _ _) fun s _ ↦ by
            rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (a := x) (b := y) (c := x + 2 * Real.pi)
        (hic.intervalIntegrable _ _) (hic.intervalIntegrable _ _)
      have hrem : 0 ≤ ∫ s in y..(x + 2 * Real.pi), 2 * |u s| * |deriv u s| :=
        intervalIntegral.integral_nonneg (μ := volume) hy.2 fun _ _ ↦ by positivity
      linarith
    have hper_int : (∫ s in x..(x + 2 * Real.pi), 2 * |u s| * |deriv u s|) =
        2 * ∫ s in (0 : ℝ)..(2 * Real.pi), |u s| * |deriv u s| := by
      have hp : Function.Periodic (fun s ↦ 2 * |u s| * |deriv u s|) (2 * Real.pi) := fun s ↦ by
        have hd_per := periodic_deriv_2pi hu_per s
        dsimp only; rw [hu_per s, hd_per]
      simpa [intervalIntegral.integral_const_mul, mul_assoc] using
        Function.Periodic.intervalIntegral_add_eq hp x 0
    have hbound : u x ^ 2 - u y ^ 2 ≤ |u y ^ 2 - u x ^ 2| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hint_sq : (2 * Real.pi) * u x ^ 2 ≤
    A + (2 * Real.pi) * (2 * (Real.sqrt A * Real.sqrt B)) := by
    have hi_lhs : IntervalIntegrable (fun _ : ℝ ↦ u x ^ 2) volume x (x + 2 * Real.pi) :=
      continuous_const.intervalIntegrable _ _
    have hi_rhs : IntervalIntegrable (fun y ↦ u y ^ 2 + 2 * (Real.sqrt A * Real.sqrt B))
        volume x (x + 2 * Real.pi) :=
      ((hu_reg.continuous.pow 2).add continuous_const).intervalIntegrable _ _
    have hm := intervalIntegral.integral_mono_on (by linarith [Real.two_pi_pos]) hi_lhs hi_rhs hpt
    have hadd : (∫ y in x..(x + 2 * Real.pi), u y ^ 2 + 2 * (Real.sqrt A * Real.sqrt B)) =
        (∫ y in x..(x + 2 * Real.pi), u y ^ 2) +
          ∫ _ in x..(x + 2 * Real.pi), 2 * (Real.sqrt A * Real.sqrt B) :=
      intervalIntegral.integral_add ((hu_reg.continuous.pow 2).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
    have hper_u2 : (∫ y in x..(x + 2 * Real.pi), u y ^ 2) = A := by
      have hp : Function.Periodic (fun y ↦ u y ^ 2) (2 * Real.pi) := fun y ↦ by
        dsimp only; rw [hu_per y]
      simpa using Function.Periodic.intervalIntegral_add_eq hp x 0
    simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hm hadd
    linarith
  have h2pi_ge1 : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  have hux2 : u x ^ 2 ≤ A + 2 * (Real.sqrt A * Real.sqrt B) := by
    have h1 := div_le_div_of_nonneg_right hint_sq Real.two_pi_pos.le
    rw [mul_comm (2 * Real.pi) (u x ^ 2), mul_div_cancel_right₀ _ Real.two_pi_pos.ne',
      add_div, mul_comm (2 * Real.pi), mul_div_cancel_right₀ _ Real.two_pi_pos.ne'] at h1
    have h2 : A / (2 * Real.pi) ≤ A := div_le_self hA_nn h2pi_ge1
    linarith
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hA_n : A ≤ (1 / (N : ℝ)) * (2 * periodicHmSq 3 F) := by
    have hinv : 1 / ((N : ℝ) ^ 2) ≤ 1 / (N : ℝ) :=
      one_div_le_one_div_of_le hN_pos hN_le_sq
    exact hA_bd.trans (mul_le_mul_of_nonneg_right hinv (by linarith [zero_le_periodicHmSq 3 F]))
  have hAB_bd : 2 * (Real.sqrt A * Real.sqrt B) ≤ (4 / (N : ℝ)) * periodicHmSq 3 F := by
    have hrtA : Real.sqrt A ≤ (1 / (N : ℝ)) * Real.sqrt (2 * periodicHmSq 3 F) := by
      refine (Real.sqrt_le_sqrt hA_bd).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv, Real.sqrt_sq hN_pos.le, one_div]
    have hrtB : Real.sqrt B ≤ Real.sqrt (2 * periodicHmSq 3 F) := Real.sqrt_le_sqrt hB_bd
    have hprod := mul_le_mul hrtA hrtB (Real.sqrt_nonneg _) (by positivity)
    have hsq2 : Real.sqrt (2 * periodicHmSq 3 F) * Real.sqrt (2 * periodicHmSq 3 F) =
        2 * periodicHmSq 3 F :=
      Real.mul_self_sqrt (by linarith [zero_le_periodicHmSq 3 F])
    calc 2 * (Real.sqrt A * Real.sqrt B)
        ≤ 2 * (((1 / (N : ℝ)) * Real.sqrt (2 * periodicHmSq 3 F)) *
            Real.sqrt (2 * periodicHmSq 3 F)) := by linarith
      _ = (2 / (N : ℝ)) * (Real.sqrt (2 * periodicHmSq 3 F) *
            Real.sqrt (2 * periodicHmSq 3 F)) := by ring
      _ = (4 / (N : ℝ)) * periodicHmSq 3 F := by rw [hsq2]; ring
  have hux2_bd : u x ^ 2 ≤ 36 * ((1 / (N : ℝ)) * periodicHmSq 3 F) := by
    have hhm : 0 ≤ periodicHmSq 3 F := zero_le_periodicHmSq 3 F
    have hpos : 0 ≤ (1 / (N : ℝ)) * periodicHmSq 3 F := by positivity
    have h1 : A + 2 * (Real.sqrt A * Real.sqrt B) ≤ 6 * ((1 / (N : ℝ)) * periodicHmSq 3 F) := by
      linarith [show (4 / (N : ℝ)) * periodicHmSq 3 F = 4 * ((1 / (N : ℝ)) * periodicHmSq 3 F) by
        ring, show (1 / (N : ℝ)) * (2 * periodicHmSq 3 F) =
        2 * ((1 / (N : ℝ)) * periodicHmSq 3 F) by ring]
    linarith
  have hrt := Real.sqrt_le_sqrt hux2_bd
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (by norm_num),
    show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hrt
  simpa only [u, iteratedDeriv_trigProj k N hF_per hFk] using hrt

theorem tendsto_intervalIntegral_of_uniform {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b)
    {gN : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hgN : ∀ N, ContinuousOn (gN N) (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hunif : ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ s ∈ Icc a b, |gN N s - g s| < ε) :
    Tendsto (fun N ↦ ∫ s in a..t, gN N s) atTop (nhds (∫ s in a..t, g s)) := by
  have hsub : Icc a t ⊆ Icc a b := fun s hs ↦ ⟨hs.1, hs.2.trans ht.2⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  have hden : 0 < (b - a) + 1 := by linarith
  obtain ⟨N₀, hN₀⟩ := hunif (ε / ((b - a) + 1)) (div_pos hε hden)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq]
  have hiN := ((hgN N).mono hsub).intervalIntegrable_of_Icc (μ := volume) ht.1
  have hi := (hg.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht.1
  rw [← intervalIntegral.integral_sub hiN hi]
  refine ((intervalIntegral.abs_integral_le_integral_abs ht.1).trans
    (intervalIntegral.integral_mono_on ht.1 (g := fun _ ↦ ε / ((b - a) + 1))
      (hiN.sub hi).abs (continuous_const.intervalIntegrable _ _)
      fun s hs ↦ (hN₀ N hN s (hsub hs)).le)).trans_lt ?_
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hle : t - a < (b - a) + 1 := by linarith [ht.2]
  exact (mul_lt_mul_of_pos_right hle (div_pos hε hden)).trans_eq (mul_div_cancel₀ ε hden.ne')

private lemma continuousOn_comp_jet_Icc {a b : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc a b)) :
    ContinuousOn (fun s ↦ g (φ s)) (Icc a b) :=
  hg.comp_continuousOn hφ

theorem iteratedDeriv_comp_eq_jet {k : ℕ} (hk : k ≤ 2) {g w : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hw : ContDiff ℝ 2 w) (x : ℝ) :
    iteratedDeriv k (g ∘ w) x =
      if k = 0 then g (w x)
      else if k = 1 then deriv g (w x) * deriv w x
      else iteratedDeriv 2 g (w x) * deriv w x ^ 2 + deriv g (w x) * iteratedDeriv 2 w x := by
  rcases Nat.le_succ_iff.mp hk with hk1 | rfl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · simp
    · simp [iteratedDeriv_comp_one (hg.of_le (by norm_num)) (hw.of_le (by norm_num)) x]
  · simp [iteratedDeriv_comp_two hg hw x]

theorem iteratedDeriv_mul_deriv_eq_jet {k : ℕ} (hk : k ≤ 2) {h u w : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (hw : ContDiff ℝ 2 w) (hu : ContDiff ℝ 3 u) (x : ℝ) :
    iteratedDeriv k (fun y ↦ h (w y) * deriv u y) x =
      if k = 0 then h (w x) * deriv u x
      else if k = 1 then
        h (w x) * iteratedDeriv 2 u x + (deriv h (w x) * deriv w x) * deriv u x
      else
        h (w x) * iteratedDeriv 3 u x +
          2 * (deriv h (w x) * deriv w x) * iteratedDeriv 2 u x +
          (iteratedDeriv 2 h (w x) * deriv w x ^ 2 +
            deriv h (w x) * iteratedDeriv 2 w x) * deriv u x := by
  have hk' : k ≤ 2 := hk
  have hhk : ContDiff ℝ k h := hh.of_le (by exact_mod_cast hk')
  have hwk : ContDiff ℝ k w := hw.of_le (by exact_mod_cast hk')
  have huk1 : ContDiff ℝ (k + 1 : ℕ) u := hu.of_le (by exact_mod_cast (by omega : k + 1 ≤ 3))
  have hrew : (fun y ↦ h (w y) * deriv u y) = fun y ↦ (h ∘ w) y * deriv u y := rfl
  rw [hrew, iteratedDeriv_mul_deriv_eq (hhk.comp hwk) huk1 x]
  simp only [Function.comp_apply]
  rcases Nat.le_succ_iff.mp hk with hk1 | rfl
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
    · simp
    · simp [iteratedDeriv_comp_one (hh.of_le (by norm_num)) (hw.of_le (by norm_num)) x]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [iteratedDeriv_comp_one (hh.of_le (by norm_num)) (hw.of_le (by norm_num)) x,
      iteratedDeriv_comp_two hh hw x]
    ring

private def symmJetCompJet (g : ℝ → ℝ) (k : ℕ) (wj : Fin 4 → ℝ) : ℝ :=
  if k = 0 then g (wj 0)
  else if k = 1 then deriv g (wj 0) * wj 1
  else iteratedDeriv 2 g (wj 0) * wj 1 ^ 2 + deriv g (wj 0) * wj 2

private lemma continuous_symmJetCompJet {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (k : ℕ) :
    Continuous (symmJetCompJet g k) := by
  have hg0 : Continuous g := hg.continuous
  have hg1 : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  have hg2 : Continuous (iteratedDeriv 2 g) := hg.continuous_iteratedDeriv' 2
  unfold symmJetCompJet
  split_ifs
  · exact hg0.comp (continuous_apply 0)
  · exact (hg1.comp (continuous_apply 0)).mul (continuous_apply 1)
  · exact ((hg2.comp (continuous_apply 0)).mul ((continuous_apply 1).pow 2)).add
      ((hg1.comp (continuous_apply 0)).mul (continuous_apply 2))

private def symmJetMulDerivJet (h : ℝ → ℝ) (k : ℕ) (wj uj : Fin 4 → ℝ) : ℝ :=
  if k = 0 then h (wj 0) * uj 1
  else if k = 1 then h (wj 0) * uj 2 + (deriv h (wj 0) * wj 1) * uj 1
  else
    h (wj 0) * uj 3 + 2 * (deriv h (wj 0) * wj 1) * uj 2 +
      (iteratedDeriv 2 h (wj 0) * wj 1 ^ 2 + deriv h (wj 0) * wj 2) * uj 1

private lemma continuous_symmJetMulDerivJet {h : ℝ → ℝ} (hh : ContDiff ℝ 2 h) (k : ℕ) :
    Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ symmJetMulDerivJet h k p.1 p.2) := by
  have hh0 : Continuous h := hh.continuous
  have hh1 : Continuous (deriv h) := hh.continuous_deriv (by norm_num)
  have hh2 : Continuous (iteratedDeriv 2 h) := hh.continuous_iteratedDeriv' 2
  have hw0 : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ p.1 0) :=
    (continuous_apply 0).comp continuous_fst
  have hw1 : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ p.1 1) :=
    (continuous_apply 1).comp continuous_fst
  have hw2 : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ p.1 2) :=
    (continuous_apply 2).comp continuous_fst
  have hu1 : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ p.2 1) :=
    (continuous_apply 1).comp continuous_snd
  have hu2 : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ p.2 2) :=
    (continuous_apply 2).comp continuous_snd
  have hu3 : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ p.2 3) :=
    (continuous_apply 3).comp continuous_snd
  unfold symmJetMulDerivJet
  split_ifs
  · exact (hh0.comp hw0).mul hu1
  · exact ((hh0.comp hw0).mul hu2).add (((hh1.comp hw0).mul hw1).mul hu1)
  · exact (((hh0.comp hw0).mul hu3).add (((continuous_const.mul ((hh1.comp hw0).mul hw1)).mul
      hu2))).add ((((hh2.comp hw0).mul (hw1.pow 2)).add ((hh1.comp hw0).mul hw2)).mul hu1)

/-- Jet-coordinate evaluation of `iteratedDeriv k (symmF ...)` (`isF = true`) or
`iteratedDeriv k (symmG ...)` (`isF = false`) for `k ≤ 2`. -/
def symmJetEval (wSrc : ℝ → ℝ) (α K : ℝ) (k : ℕ) (isF : Bool)
    (p : ℝ × ((Fin 4 → ℝ) × (Fin 4 → ℝ))) : ℝ :=
  let s := p.1
  let wj := p.2.1
  let zj := p.2.2
  if isF then
    -(α * (1 - 3 * K) / s) *
        (wj (Fin.ofNat 4 k) + symmJetCompJet symmDampNonlin k wj) -
      s ^ (-α) * (symmJetMulDerivJet (symmTransA K) k wj wj +
        symmJetMulDerivJet (symmCoupB K) k wj zj) +
      α * (1 - K) * (1 - 3 * K) * wSrc s * symmJetCompJet (symmReactW K) k wj
  else
    -(s ^ (-α)) * (symmJetMulDerivJet (symmCoupB K) k wj wj +
        symmJetMulDerivJet (symmTransA K) k wj zj) +
      α * Real.sqrt K * (1 - 3 * K) * wSrc s * symmJetCompJet (symmReactZ K) k wj

theorem symmJetEval_eq_iteratedDeriv {wSrc : ℝ → ℝ} {α K : ℝ} (hK : K < 1) {k : ℕ} (hk : k ≤ 2)
    (s : ℝ) {w z : ℝ → ℝ} (hw : ContDiff ℝ 3 w) (hz : ContDiff ℝ 3 z) (x : ℝ) :
    iteratedDeriv k (symmF wSrc α K s w z) x =
      symmJetEval wSrc α K k true
        (s, (fun j : Fin 4 ↦ iteratedDeriv j.1 w x, fun j : Fin 4 ↦ iteratedDeriv j.1 z x)) ∧
    iteratedDeriv k (symmG wSrc α K s w z) x =
      symmJetEval wSrc α K k false
        (s, (fun j : Fin 4 ↦ iteratedDeriv j.1 w x, fun j : Fin 4 ↦ iteratedDeriv j.1 z x)) := by
  have hA2 : ContDiff ℝ 2 (symmTransA K) := contDiff_symmTransA hK
  have hB2 : ContDiff ℝ 2 (symmCoupB K) := contDiff_symmCoupB hK
  have hD2 : ContDiff ℝ 2 symmDampNonlin := contDiff_symmDampNonlin (n := (2 : ℕ∞))
  have hRW2 : ContDiff ℝ 2 (symmReactW K) := contDiff_symmReactW hK (n := (2 : ℕ∞))
  have hRZ2 : ContDiff ℝ 2 (symmReactZ K) := contDiff_symmReactZ hK (n := (2 : ℕ∞))
  have hw2 : ContDiff ℝ 2 w := hw.of_le (by norm_num)
  have hz2 : ContDiff ℝ 2 z := hz.of_le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [iteratedDeriv_symmF_eq (n := 2) hk wSrc α hK s hw hz x,
      iteratedDeriv_comp_eq_jet hk hD2 hw2 x,
      iteratedDeriv_comp_eq_jet hk hRW2 hw2 x,
      iteratedDeriv_mul_deriv_eq_jet hk hA2 hw2 hw x,
      iteratedDeriv_mul_deriv_eq_jet hk hB2 hw2 hz x]
    rcases Nat.le_succ_iff.mp hk with hk1 | rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;>
        simp [symmJetEval, symmJetCompJet, symmJetMulDerivJet]
    · simp [symmJetEval, symmJetCompJet, symmJetMulDerivJet]
  · rw [iteratedDeriv_symmG_eq (n := 2) hk wSrc α hK s hw hz x,
      iteratedDeriv_comp_eq_jet hk hRZ2 hw2 x,
      iteratedDeriv_mul_deriv_eq_jet hk hB2 hw2 hw x,
      iteratedDeriv_mul_deriv_eq_jet hk hA2 hw2 hz x]
    rcases Nat.le_succ_iff.mp hk with hk1 | rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;>
        simp [symmJetEval, symmJetCompJet, symmJetMulDerivJet]
    · simp [symmJetEval, symmJetCompJet, symmJetMulDerivJet]

theorem continuousOn_symmJetEval {wSrc : ℝ → ℝ} {α K a : ℝ} (hK : K < 1) (ha : 1 ≤ a)
    (hwSrc : ContinuousOn wSrc (Ici 1)) (k : ℕ) (isF : Bool) :
    ContinuousOn (symmJetEval wSrc α K k isF) (Ici a ×ˢ univ) := by
  have hA2 : ContDiff ℝ 2 (symmTransA K) := contDiff_symmTransA hK
  have hB2 : ContDiff ℝ 2 (symmCoupB K) := contDiff_symmCoupB hK
  have hD2 : ContDiff ℝ 2 symmDampNonlin := contDiff_symmDampNonlin (n := (2 : ℕ∞))
  have hRW2 : ContDiff ℝ 2 (symmReactW K) := contDiff_symmReactW hK (n := (2 : ℕ∞))
  have hRZ2 : ContDiff ℝ 2 (symmReactZ K) := contDiff_symmReactZ hK (n := (2 : ℕ∞))
  have hs_ne : ∀ p ∈ (Ici a ×ˢ (univ : Set ((Fin 4 → ℝ) × (Fin 4 → ℝ)))), p.1 ≠ 0 :=
    fun p hp ↦ by have hp1 : a ≤ p.1 := hp.1; linarith
  have hrpow : ContinuousOn (fun p : ℝ × ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ↦ p.1 ^ (-α))
      (Ici a ×ˢ univ) := ContinuousOn.rpow_const continuousOn_fst fun p hp ↦ Or.inl (hs_ne p hp)
  have hwSrc_on : ContinuousOn (fun p : ℝ × ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ↦ wSrc p.1)
      (Ici a ×ˢ univ) :=
    hwSrc.comp continuousOn_fst fun p hp ↦ ha.trans hp.1
  have hwj : ContinuousOn (fun p : ℝ × ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ↦ p.2.1) (Ici a ×ˢ univ) :=
    continuous_fst.comp_continuousOn continuousOn_snd
  have hzj : ContinuousOn (fun p : ℝ × ((Fin 4 → ℝ) × (Fin 4 → ℝ)) ↦ p.2.2) (Ici a ×ˢ univ) :=
    continuous_snd.comp_continuousOn continuousOn_snd
  unfold symmJetEval
  cases isF
  · simp only [Bool.false_eq_true, ite_false]
    exact ContinuousOn.add
      (hrpow.neg.mul (((continuous_symmJetMulDerivJet hB2 k).comp_continuousOn
          (hwj.prodMk hwj)).add ((continuous_symmJetMulDerivJet hA2 k).comp_continuousOn
          (hwj.prodMk hzj))))
      ((continuousOn_const.mul hwSrc_on).mul
        ((continuous_symmJetCompJet hRZ2 k).comp_continuousOn hwj))
  · simp only [ite_true]
    exact ContinuousOn.add (ContinuousOn.sub
      (((continuousOn_const.div continuousOn_fst hs_ne).neg).mul
        (((continuous_apply (Fin.ofNat 4 k)).comp_continuousOn hwj).add
          ((continuous_symmJetCompJet hD2 k).comp_continuousOn hwj)))
      (hrpow.mul (((continuous_symmJetMulDerivJet hA2 k).comp_continuousOn
          (hwj.prodMk hwj)).add ((continuous_symmJetMulDerivJet hB2 k).comp_continuousOn
          (hwj.prodMk hzj)))))
      ((continuousOn_const.mul hwSrc_on).mul
        ((continuous_symmJetCompJet hRW2 k).comp_continuousOn hwj))

theorem continuousOn_jet4_Icc {a b : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : ∀ j ≤ 3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv j (φ p.1) p.2) (Icc a b ×ˢ univ))
    (x : ℝ) :
    ContinuousOn (fun s ↦ (fun j : Fin 4 ↦ iteratedDeriv j.1 (φ s) x)) (Icc a b) := by
  refine continuousOn_pi.mpr fun j ↦ ?_
  have hj := hφ j.1 (by omega)
  exact hj.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, trivial⟩

theorem symmFG_jet_uniform_tendsto {wSrc : ℝ → ℝ} {α K a b : ℝ} (hK : K < 1) (ha : 1 ≤ a)
    (hwSrc : ContinuousOn wSrc (Ici 1))
    {W Z : ℕ → ℝ → ℝ → ℝ} {w z : ℝ → ℝ → ℝ}
    (hW3 : ∀ N, ∀ s ∈ Icc a b, ContDiff ℝ 3 (W N s))
    (hZ3 : ∀ N, ∀ s ∈ Icc a b, ContDiff ℝ 3 (Z N s))
    (hw3 : ∀ s ∈ Icc a b, ContDiff ℝ 3 (w s))
    (hz3 : ∀ s ∈ Icc a b, ContDiff ℝ 3 (z s))
    (hw_cont : ∀ j ≤
      3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv j (w p.1) p.2) (Icc a b ×ˢ univ))
    (hz_cont : ∀ j ≤
      3, ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv j (z p.1) p.2) (Icc a b ×ˢ univ))
    (hw_unif : ∀ j ≤ 3, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ s ∈ Icc a b, ∀ x,
      |iteratedDeriv j (W N s) x - iteratedDeriv j (w s) x| < ε)
    (hz_unif : ∀ j ≤ 3, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ s ∈ Icc a b, ∀ x,
      |iteratedDeriv j (Z N s) x - iteratedDeriv j (z s) x| < ε)
    {k : ℕ} (hk : k ≤ 2) (x : ℝ) :
    (∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ s ∈ Icc a b,
      |iteratedDeriv k (symmF wSrc α K s (W N s) (Z N s)) x -
        iteratedDeriv k (symmF wSrc α K s (w s) (z s)) x| < ε) ∧
    (∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ s ∈ Icc a b,
      |iteratedDeriv k (symmG wSrc α K s (W N s) (Z N s)) x -
        iteratedDeriv k (symmG wSrc α K s (w s) (z s)) x| < ε) := by
  rcases le_or_gt a b with hab | hba
  · let jet : (ℝ → ℝ → ℝ) → ℝ → (Fin 4 → ℝ) := fun φ s j ↦ iteratedDeriv j.1 (φ s) x
    have hjw_c : ContinuousOn (jet w) (Icc a b) := continuousOn_jet4_Icc hw_cont x
    have hjz_c : ContinuousOn (jet z) (Icc a b) := continuousOn_jet4_Icc hz_cont x
    obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn hjw_c
    obtain ⟨Bz, hBz⟩ := isCompact_Icc.exists_bound_of_continuousOn hjz_c
    set R : ℝ := max (max Bw Bz) 0 + 1
    have hR_pos : 0 < R := by positivity
    let K_jet : Set (ℝ × ((Fin 4 → ℝ) × (Fin 4 → ℝ))) :=
      Icc a b ×ˢ (Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R)
    have hK_comp : IsCompact K_jet :=
      isCompact_Icc.prod ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R))
    have hK_sub : K_jet ⊆ Ici a ×ˢ univ :=
      prod_mono (fun _ hs ↦ hs.1) (subset_univ _)
    have hunif_eval : ∀ isF : Bool, UniformContinuousOn (symmJetEval wSrc α K k isF) K_jet :=
      fun isF ↦ hK_comp.uniformContinuousOn_of_continuous
        ((continuousOn_symmJetEval hK ha hwSrc k isF).mono hK_sub)
    have hlim_mem : ∀ s ∈ Icc a b, (s, (jet w s, jet z s)) ∈ K_jet := fun s hs ↦ by
      refine ⟨hs, ⟨?_, ?_⟩⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hbw : ‖jet w s‖ ≤ Bw := hBw s hs
        have h1 : Bw ≤ max Bw Bz := le_max_left Bw Bz
        have h2 : max Bw Bz ≤ max (max Bw Bz) 0 := le_max_left _ 0
        linarith
      · rw [Metric.mem_closedBall, dist_zero_right]
        have hbz : ‖jet z s‖ ≤ Bz := hBz s hs
        have h1 : Bz ≤ max Bw Bz := le_max_right Bw Bz
        have h2 : max Bw Bz ≤ max (max Bw Bz) 0 := le_max_left _ 0
        linarith
    have hunif_isF : ∀ isF : Bool, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ s ∈ Icc a b,
        |symmJetEval wSrc α K k isF (s, (jet (W N) s, jet (Z N) s)) -
          symmJetEval wSrc α K k isF (s, (jet w s, jet z s))| < ε := by
      intro isF ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp (hunif_eval isF) ε hε
      set η : ℝ := min 1 (δ / 2)
      have hη_pos : 0 < η := lt_min zero_lt_one (half_pos hδ_pos)
      obtain ⟨Nw0, hNw0⟩ := hw_unif 0 (by norm_num) η hη_pos
      obtain ⟨Nw1, hNw1⟩ := hw_unif 1 (by norm_num) η hη_pos
      obtain ⟨Nw2, hNw2⟩ := hw_unif 2 (by norm_num) η hη_pos
      obtain ⟨Nw3, hNw3⟩ := hw_unif 3 (by norm_num) η hη_pos
      obtain ⟨Nz0, hNz0⟩ := hz_unif 0 (by norm_num) η hη_pos
      obtain ⟨Nz1, hNz1⟩ := hz_unif 1 (by norm_num) η hη_pos
      obtain ⟨Nz2, hNz2⟩ := hz_unif 2 (by norm_num) η hη_pos
      obtain ⟨Nz3, hNz3⟩ := hz_unif 3 (by norm_num) η hη_pos
      refine ⟨max (max (max Nw0 Nw1) (max Nw2 Nw3)) (max (max Nz0 Nz1) (max Nz2 Nz3)),
        fun N hN s hs ↦ ?_⟩
      have hw_j : ∀ j : Fin 4, |jet (W N) s j - jet w s j| < η := fun j ↦ by
        fin_cases j
        · exact hNw0 N (by omega) s hs x
        · exact hNw1 N (by omega) s hs x
        · exact hNw2 N (by omega) s hs x
        · exact hNw3 N (by omega) s hs x
      have hz_j : ∀ j : Fin 4, |jet (Z N) s j - jet z s j| < η := fun j ↦ by
        fin_cases j
        · exact hNz0 N (by omega) s hs x
        · exact hNz1 N (by omega) s hs x
        · exact hNz2 N (by omega) s hs x
        · exact hNz3 N (by omega) s hs x
      have hdw_dist : dist (jet (W N) s) (jet w s) < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro j; rw [Real.dist_eq]
        exact (hw_j j).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
      have hdz_dist : dist (jet (Z N) s) (jet z s) < δ := by
        rw [dist_pi_lt_iff hδ_pos]
        intro j; rw [Real.dist_eq]
        exact (hz_j j).trans_le ((min_le_right _ _).trans (half_lt_self hδ_pos).le)
      have hWN_mem : jet (W N) s ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
        intro j
        have h1 : |jet w s j| ≤ Bw := (norm_le_pi_norm (jet w s) j).trans (hBw s hs)
        have htri := abs_add_le (jet (W N) s j - jet w s j) (jet w s j)
        rw [sub_add_cancel] at htri
        have hη1 : η ≤ 1 := min_le_left _ _
        have hjlt := hw_j j
        rw [Real.norm_eq_abs]
        have hm1 : Bw ≤ max Bw Bz := le_max_left Bw Bz
        have hm2 : max Bw Bz ≤ max (max Bw Bz) 0 := le_max_left _ 0
        linarith
      have hZN_mem : jet (Z N) s ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
        intro j
        have h1 : |jet z s j| ≤ Bz := (norm_le_pi_norm (jet z s) j).trans (hBz s hs)
        have htri := abs_add_le (jet (Z N) s j - jet z s j) (jet z s j)
        rw [sub_add_cancel] at htri
        have hη1 : η ≤ 1 := min_le_left _ _
        have hjlt := hz_j j
        rw [Real.norm_eq_abs]
        have hm1 : Bz ≤ max Bw Bz := le_max_right Bw Bz
        have hm2 : max Bw Bz ≤ max (max Bw Bz) 0 := le_max_left _ 0
        linarith
      have hpt_dist : dist (s, (jet (W N) s, jet (Z N) s)) (s, (jet w s, jet z s)) < δ := by
        rw [Prod.dist_eq, Prod.dist_eq, dist_self]
        exact max_lt hδ_pos (max_lt hdw_dist hdz_dist)
      simpa only [Real.dist_eq] using hδ (s, (jet (W N) s, jet (Z N) s)) ⟨hs, hWN_mem, hZN_mem⟩
        (s, (jet w s, jet z s)) (hlim_mem s hs) hpt_dist
    refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
    · obtain ⟨N₀, hN₀⟩ := hunif_isF true ε hε
      refine ⟨N₀, fun N hN s hs ↦ ?_⟩
      rw [(symmJetEval_eq_iteratedDeriv hK hk s (hW3 N s hs) (hZ3 N s hs) x).1,
        (symmJetEval_eq_iteratedDeriv hK hk s (hw3 s hs) (hz3 s hs) x).1]
      exact hN₀ N hN s hs
    · obtain ⟨N₀, hN₀⟩ := hunif_isF false ε hε
      refine ⟨N₀, fun N hN s hs ↦ ?_⟩
      rw [(symmJetEval_eq_iteratedDeriv hK hk s (hW3 N s hs) (hZ3 N s hs) x).2,
        (symmJetEval_eq_iteratedDeriv hK hk s (hw3 s hs) (hz3 s hs) x).2]
      exact hN₀ N hN s hs
  · have hemp : Icc a b = ∅ := Icc_eq_empty_of_lt hba
    refine ⟨fun ε _ ↦ ⟨0, fun _ _ s hs ↦ absurd hs (hemp ▸ notMem_empty s)⟩,
      fun ε _ ↦ ⟨0, fun _ _ s hs ↦ absurd hs (hemp ▸ notMem_empty s)⟩⟩

end Papers.arxiv_2405_03431
