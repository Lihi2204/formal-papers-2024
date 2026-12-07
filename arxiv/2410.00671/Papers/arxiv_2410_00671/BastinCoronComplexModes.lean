module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Gugat, "New Lyapunov functions for
   systems with source terms", arXiv:2410.00671v1, https://arxiv.org/abs/2410.00671. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_00671.BastinCoronSpectral

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Complex Eigenmode Instability and Full Proposition 1 for the Bastin--Coron System

This module completes the spectral instability analysis of the closed-loop Bastin--Coron
$2 \times 2$ hyperbolic balance system in Martin Gugat, *New Lyapunov functions for systems with
source terms* (`arXiv:2410.00671v1`):

- **Complex-to-real eigenmode bridge**: any nonzero root $z \in \mathbb{C}$ of the characteristic
  equation $(z + k\mathcal{M}) \exp((z - \mathcal{M}^2 / z) L) = \mathcal{M} + kz$ with
  $\mathrm{Re}(\lambda) \ge 0$, $\mathrm{Im}(\lambda) > 0$, and
  $\mathrm{Re}(\mathcal{M}^2 - z^2) \ne 0$ (where $\lambda = \frac{1}{2}(z + \mathcal{M}^2/z)$)
  yields a classical $C^1$ real solution whose $L^2(0, L)^2$ norm fails to decay exponentially.
- **Section 5 Remark (Lichtner 2008 / Theorem 2.4 of Bastin--Coron, $|k| < 1$ necessity)**:
  - `HyperbolicBalance.bastinCoron_unstable_of_one_lt_abs`: instability for all $|k| > 1$ and all
    $\mathcal{M} \in \mathbb{R}$, proved via a Banach fixed-point construction of high-frequency
    complex eigenvalues with $\mathrm{Re}(\lambda) > 0$.
  - `HyperbolicBalance.bastinCoron_unstable_of_abs_eq_one`: instability for all $|k| = 1$ and all
    $\mathcal{M} \in \mathbb{R}$, proved via explicit purely imaginary high-frequency eigenmodes.
  - `HyperbolicBalance.bastinCoron_abs_lt_one_of_exponentiallyStable`: exponential stability forces
    $|k| < 1$ for every $\mathcal{M} \in \mathbb{R}$ and $L > 0$.
- **Section 2, Proposition 1**:
  - `HyperbolicBalance.bastinCoron_non_stabilizable_of_large_source`: unrestricted
    non-stabilizability for all $k \in \mathbb{R}$ whenever $\mathcal{M} > 0$, $L > 0$, and
    $\mathcal{M} L \ge \pi$.

All proofs use only standard Lean axioms.

## Source correspondence

- `main.tex`:
  - Section 2, Proposition 1 (`main.tex:203-212`):
    `bastinCoron_non_stabilizable_of_large_source`.
  - Section 5, Remark 1 (`main.tex:1111-1114`, Lichtner 2008, $|k| < 1$ necessary condition):
    `bastinCoron_unstable_of_one_lt_abs`, `bastinCoron_unstable_of_abs_eq_one`,
    `bastinCoron_abs_lt_one_of_exponentiallyStable`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set TopologicalSpace
open scoped Topology NNReal

namespace Papers.arxiv_2410_00671.HyperbolicBalance

/-! ### 1. Shared Complex-to-Real Eigenmode Bridge -/

private lemma restrict_Ioo_eq_Ioc_cm (L : ℝ) :
    volume.restrict (Set.Ioo (0 : ℝ) L) = volume.restrict (Set.Ioc (0 : ℝ) L) :=
  Measure.restrict_congr_set (s := Set.Ioo 0 L) (t := Set.Ioc 0 L) MeasureTheory.Ioo_ae_eq_Ioc

private lemma eqOn_Ioo_zero_of_ae_eq_cm {L : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ioo 0 L))
    (hae : f =ᵐ[volume.restrict (Set.Ioo 0 L)] 0) :
    Set.EqOn f 0 (Set.Ioo 0 L) := by
  intro x hx
  by_contra hne
  have hpos : 0 < |f x| := abs_pos.mpr hne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hf x hx (|f x| / 2) (half_pos hpos)
  set a := max 0 (x - δ / 2)
  set b := min L (x + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    refine ⟨⟨lt_trans hx.1 hx.2, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
  have hsub : Set.Ioo a b ⊆ Set.Ioo 0 L := fun y hy ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) hy.1, lt_of_lt_of_le hy.2 (min_le_left _ _)⟩
  have hvol : 0 < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hae_ab : f =ᵐ[volume.restrict (Set.Ioo a b)] 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub hae
  have hne_ab : ∀ y ∈ Set.Ioo a b, f y ≠ 0 := by
    intro y hy hfy
    have hdist : dist y x < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x - δ / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
      have h2 : y < x + δ / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
      constructor <;> linarith
    have hlt := hδ y (hsub hy) hdist
    rw [hfy, Real.dist_eq, zero_sub, abs_neg] at hlt
    linarith
  have hempty : ({y | f y ≠ 0} ∩ Set.Ioo a b) = Set.Ioo a b :=
    Set.inter_eq_right.mpr hne_ab
  have hzero_vol : volume (Set.Ioo a b) = 0 := by
    have hcompl : volume.restrict (Set.Ioo a b) {y | f y ≠ 0} = 0 := hae_ab
    rw [Measure.restrict_apply' measurableSet_Ioo] at hcompl
    rwa [← hempty]
  exact hvol.ne' hzero_vol

private lemma trajectory_norm_pos_of_snd_zero_ne {L M k : ℝ} (hL : 0 < L)
    {δPos δNeg : ℝ → ℝ → ℝ} (hsol : IsClassicalBastinCoronSol L M k δPos δNeg)
    (hne0 : δNeg 0 0 ≠ 0) :
    0 < ‖classicalBastinCoronTrajectory hsol 0‖ := by
  by_contra! hle
  have hz : classicalBastinCoronTrajectory hsol 0 = 0 := norm_le_zero_iff.mp hle
  have hcont2 : ContinuousOn (δNeg 0) (Set.Icc 0 L) :=
    hsol.2.1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨le_rfl, hx⟩
  have hae2 : δNeg 0 =ᵐ[volume.restrict (Set.Ioo 0 L)] 0 := by
    have h1 := coeFn_toBastinCoronState_snd (δPos 0) (δNeg 0)
      (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)
    have htraj : classicalBastinCoronTrajectory hsol 0 =
        toBastinCoronState (δPos 0) (δNeg 0) (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl) :=
      classicalBastinCoronTrajectory_of_nonneg hsol le_rfl _ _
    rw [← htraj, hz, WithLp.ofLp_zero, Prod.snd_zero] at h1
    rw [restrict_Ioo_eq_Ioc_cm L]
    filter_upwards [h1, Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioc 0 L))] with y hy1 hy2
    exact hy1.symm.trans hy2
  have heq2 : Set.EqOn (δNeg 0) 0 (Set.Icc 0 L) :=
    (eqOn_Ioo_zero_of_ae_eq_cm (hcont2.mono Set.Ioo_subset_Icc_self) hae2).of_subset_closure
      hcont2 continuousOn_const Set.Ioo_subset_Icc_self (by rw [closure_Ioo hL.ne])
  exact hne0 (heq2 ⟨le_rfl, hL.le⟩)

private lemma hasDerivAt_cexp_const_mul_ofReal (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) (c * Complex.exp (c * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) x := by
      have h0 : HasDerivAt (fun t : ℝ ↦ Complex.ofRealCLM t) (Complex.ofRealCLM 1) x :=
        Complex.ofRealCLM.hasDerivAt
      simpa [Complex.ofRealCLM_apply] using h0
    simpa [mul_one] using h1.const_mul c
  have hexp := (Complex.hasDerivAt_exp (c * (x : ℂ))).scomp x hlin
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using hexp

private lemma contDiff_cexp_const_mul_ofReal (c : ℂ) :
    ContDiff ℝ 1 (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) := by
  have hexp : ContDiff ℝ 1 Complex.exp :=
    (Complex.contDiff_exp (n := 1) : ContDiff ℂ 1 Complex.exp).restrict_scalars ℝ
  have hlin : ContDiff ℝ 1 (fun t : ℝ ↦ c * (t : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.of_le le_top)
  exact hexp.comp hlin

private lemma hasDerivAt_re_of_hasDerivAt {F : ℝ → ℂ} {F' : ℂ} {x : ℝ}
    (hF : HasDerivAt F F' x) :
    HasDerivAt (fun t : ℝ ↦ (F t).re) F'.re x := by
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hF

private lemma complex_eigenmode_unstable {L M k : ℝ} (hL : 0 < L)
    {z : ℂ} (hz : z ≠ 0)
    (hchar : (z + (k : ℂ) * (M : ℂ)) * Complex.exp ((z - (M : ℂ) ^ 2 / z) * (L : ℂ)) =
      (M : ℂ) + (k : ℂ) * z)
    (hre : 0 ≤ ((z + (M : ℂ) ^ 2 / z) / 2).re)
    (him : 0 < ((z + (M : ℂ) ^ 2 / z) / 2).im)
    (hndeg : ((M : ℂ) ^ 2 - z ^ 2).re ≠ 0) :
    ¬ IsExponentiallyStableBastinCoron hL M k := by
  let lam : ℂ := (z + (M : ℂ) ^ 2 / z) / 2
  let mu : ℂ := (z - (M : ℂ) ^ 2 / z) / 2
  have h2muL : 2 * mu * (L : ℂ) = (z - (M : ℂ) ^ 2 / z) * (L : ℂ) := by
    dsimp [mu]; ring
  let a1 : ℂ := (M : ℂ) * (z + (k : ℂ) * (M : ℂ))
  let a2 : ℂ := z * ((M : ℂ) + (k : ℂ) * z)
  let b1 : ℂ := -z * (z + (k : ℂ) * (M : ℂ))
  let b2 : ℂ := (M : ℂ) * ((M : ℂ) + (k : ℂ) * z)
  let f : ℝ → ℂ := fun x ↦ a1 * Complex.exp (mu * (x : ℂ)) - a2 * Complex.exp (-mu * (x : ℂ))
  let g : ℝ → ℂ := fun x ↦ b1 * Complex.exp (mu * (x : ℂ)) + b2 * Complex.exp (-mu * (x : ℂ))
  let δPos : ℝ → ℝ → ℝ := fun t x ↦ (Complex.exp (lam * (t : ℂ)) * f x).re
  let δNeg : ℝ → ℝ → ℝ := fun t x ↦ (Complex.exp (lam * (t : ℂ)) * g x).re
  have hf_deriv : ∀ x : ℝ, HasDerivAt f
      (a1 * (mu * Complex.exp (mu * (x : ℂ))) -
        a2 * (-mu * Complex.exp (-mu * (x : ℂ)))) x := fun x ↦
    ((hasDerivAt_cexp_const_mul_ofReal mu x).const_mul a1).sub
      ((hasDerivAt_cexp_const_mul_ofReal (-mu) x).const_mul a2)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      (b1 * (mu * Complex.exp (mu * (x : ℂ))) +
        b2 * (-mu * Complex.exp (-mu * (x : ℂ)))) x := fun x ↦
    ((hasDerivAt_cexp_const_mul_ofReal mu x).const_mul b1).add
      ((hasDerivAt_cexp_const_mul_ofReal (-mu) x).const_mul b2)
  have hode_f : ∀ x : ℝ,
      lam * f x = -(a1 * (mu * Complex.exp (mu * (x : ℂ))) -
        a2 * (-mu * Complex.exp (-mu * (x : ℂ)))) - (M : ℂ) * g x := by
    intro x
    dsimp only [f, g, a1, a2, b1, b2, lam, mu]
    field_simp [hz]
    ring
  have hode_g : ∀ x : ℝ,
      lam * g x = (b1 * (mu * Complex.exp (mu * (x : ℂ))) +
        b2 * (-mu * Complex.exp (-mu * (x : ℂ)))) - (M : ℂ) * f x := by
    intro x
    dsimp only [f, g, a1, a2, b1, b2, lam, mu]
    field_simp [hz]
    ring
  have hbc0_f : f 0 = (k : ℂ) * ((M : ℂ) ^ 2 - z ^ 2) := by
    dsimp only [f, a1, a2]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  have hbc0_g : g 0 = (M : ℂ) ^ 2 - z ^ 2 := by
    dsimp only [g, b1, b2]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  have hbcL : g L = f L := by
    have hexp_mul : Complex.exp (mu * (L : ℂ)) * Complex.exp (-mu * (L : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    have hexp_sq : Complex.exp (mu * (L : ℂ)) * Complex.exp (mu * (L : ℂ)) =
        Complex.exp (2 * mu * (L : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hscaled : (f L - g L) * Complex.exp (mu * (L : ℂ)) =
        (z + (M : ℂ)) * ((z + (k : ℂ) * (M : ℂ)) * Complex.exp (2 * mu * (L : ℂ)) -
          ((M : ℂ) + (k : ℂ) * z)) := by
      calc (f L - g L) * Complex.exp (mu * (L : ℂ))
          = (z + (M : ℂ)) * ((z + (k : ℂ) * (M : ℂ)) *
              (Complex.exp (mu * (L : ℂ)) * Complex.exp (mu * (L : ℂ))) -
              ((M : ℂ) + (k : ℂ) * z) *
              (Complex.exp (mu * (L : ℂ)) * Complex.exp (-mu * (L : ℂ)))) := by
            dsimp only [f, g, a1, a2, b1, b2]; ring
        _ = (z + (M : ℂ)) * ((z + (k : ℂ) * (M : ℂ)) * Complex.exp (2 * mu * (L : ℂ)) -
              ((M : ℂ) + (k : ℂ) * z)) := by
            rw [hexp_sq, hexp_mul, mul_one]
    rw [h2muL, hchar, sub_self, mul_zero] at hscaled
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hscaled).resolve_right (Complex.exp_ne_zero _))).symm
  have hf_smooth : ContDiff ℝ 1 f :=
    (contDiff_const.mul (contDiff_cexp_const_mul_ofReal mu)).sub
      (contDiff_const.mul (contDiff_cexp_const_mul_ofReal (-mu)))
  have hg_smooth : ContDiff ℝ 1 g :=
    (contDiff_const.mul (contDiff_cexp_const_mul_ofReal mu)).add
      (contDiff_const.mul (contDiff_cexp_const_mul_ofReal (-mu)))
  have hsol : IsClassicalBastinCoronSol L M k δPos δNeg := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hc : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (Complex.exp (lam * (p.1 : ℂ)) * f p.2).re) :=
        (Complex.reCLM.contDiff.of_le le_top).comp
          (((contDiff_cexp_const_mul_ofReal lam).comp contDiff_fst).mul
            (hf_smooth.comp contDiff_snd))
      exact hc.contDiffOn
    · have hc : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (Complex.exp (lam * (p.1 : ℂ)) * g p.2).re) :=
        (Complex.reCLM.contDiff.of_le le_top).comp
          (((contDiff_cexp_const_mul_ofReal lam).comp contDiff_fst).mul
            (hg_smooth.comp contDiff_snd))
      exact hc.contDiffOn
    · intro t _ x hx
      refine ⟨?_, ?_⟩
      · have hdt : HasDerivAt (fun τ ↦ δPos τ x)
            (Complex.exp (lam * (t : ℂ)) * (lam * f x)).re t := by
          have h1 := hasDerivAt_re_of_hasDerivAt
            ((hasDerivAt_cexp_const_mul_ofReal lam t).mul_const (f x))
          exact h1.congr_deriv (by congr 1; ring)
        have hdx : HasDerivAt (fun y ↦ δPos t y)
            (Complex.exp (lam * (t : ℂ)) *
              (a1 * (mu * Complex.exp (mu * (x : ℂ))) -
                a2 * (-mu * Complex.exp (-mu * (x : ℂ))))).re x :=
          hasDerivAt_re_of_hasDerivAt ((hf_deriv x).const_mul (Complex.exp (lam * (t : ℂ))))
        rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
        refine hdt.hasDerivWithinAt.congr_deriv ?_
        rw [hode_f x]
        dsimp only [δNeg]
        have hMre : ∀ w : ℂ, ((M : ℂ) * w).re = M * w.re := fun w ↦ by simp
        rw [mul_sub, mul_neg, Complex.sub_re, Complex.neg_re,
          show Complex.exp (lam * (t : ℂ)) * ((M : ℂ) * g x) =
            (M : ℂ) * (Complex.exp (lam * (t : ℂ)) * g x) by ring, hMre]
      · have hdt : HasDerivAt (fun τ ↦ δNeg τ x)
            (Complex.exp (lam * (t : ℂ)) * (lam * g x)).re t := by
          have h1 := hasDerivAt_re_of_hasDerivAt
            ((hasDerivAt_cexp_const_mul_ofReal lam t).mul_const (g x))
          exact h1.congr_deriv (by congr 1; ring)
        have hdx : HasDerivAt (fun y ↦ δNeg t y)
            (Complex.exp (lam * (t : ℂ)) *
              (b1 * (mu * Complex.exp (mu * (x : ℂ))) +
                b2 * (-mu * Complex.exp (-mu * (x : ℂ))))).re x :=
          hasDerivAt_re_of_hasDerivAt ((hg_deriv x).const_mul (Complex.exp (lam * (t : ℂ))))
        rw [hdx.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hL x hx)]
        refine hdt.hasDerivWithinAt.congr_deriv ?_
        rw [hode_g x]
        dsimp only [δPos]
        have hMre : ∀ w : ℂ, ((M : ℂ) * w).re = M * w.re := fun w ↦ by simp
        rw [mul_sub, Complex.sub_re,
          show Complex.exp (lam * (t : ℂ)) * ((M : ℂ) * f x) =
            (M : ℂ) * (Complex.exp (lam * (t : ℂ)) * f x) by ring, hMre]
    · intro t _
      refine ⟨?_, ?_⟩
      · dsimp only [δPos, δNeg]
        rw [hbc0_f, hbc0_g]
        have hkre : ∀ w : ℂ, ((k : ℂ) * w).re = k * w.re := fun w ↦ by simp
        rw [show Complex.exp (lam * (t : ℂ)) * ((k : ℂ) * ((M : ℂ) ^ 2 - z ^ 2)) =
          (k : ℂ) * (Complex.exp (lam * (t : ℂ)) * ((M : ℂ) ^ 2 - z ^ 2)) by ring, hkre]
      · dsimp only [δPos, δNeg]; rw [hbcL]
  have hpos0 : 0 < ‖classicalBastinCoronTrajectory hsol 0‖ := by
    apply trajectory_norm_pos_of_snd_zero_ne hL hsol
    dsimp only [δNeg]
    rw [hbc0_g]
    simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] using hndeg
  have hlam_im : 0 < lam.im := him
  have hlam_re : 0 ≤ lam.re := hre
  intro hstab
  obtain ⟨C, γ, hC, hγ, hdec⟩ := hstab.classical_decay hsol
  obtain ⟨m, hm⟩ := exists_nat_gt (C * lam.im / (2 * Real.pi * γ))
  let tm : ℝ := 2 * Real.pi * (m : ℝ) / lam.im
  have htm_nonneg : 0 ≤ tm := by dsimp [tm]; positivity
  have hexp_tm : Complex.exp (lam * (tm : ℂ)) = (Real.exp (lam.re * tm) : ℂ) := by
    have hsplit : lam * (tm : ℂ) =
        ((lam.re * tm : ℝ) : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      apply Complex.ext
      · simp [tm]
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero,
          Complex.add_im, Complex.natCast_re, Complex.natCast_im, Complex.mul_re,
          Complex.I_re, Complex.I_im, mul_one, zero_mul, sub_zero, zero_add, Complex.re_ofNat]
        dsimp only [tm]
        field_simp [hlam_im.ne']
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_nat_mul,
      Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have htraj_tm : classicalBastinCoronTrajectory hsol tm =
      Real.exp (lam.re * tm) • classicalBastinCoronTrajectory hsol 0 := by
    let x0 := toBastinCoronState (δPos 0) (δNeg 0) (hsol.memLp_fst le_rfl) (hsol.memLp_snd le_rfl)
    let xt := toBastinCoronState (δPos tm) (δNeg tm)
      (hsol.memLp_fst htm_nonneg) (hsol.memLp_snd htm_nonneg)
    rw [classicalBastinCoronTrajectory_of_nonneg hsol htm_nonneg _ _,
      classicalBastinCoronTrajectory_of_nonneg hsol le_rfl _ _]
    change xt = Real.exp (lam.re * tm) • x0
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply Lp.ext
      filter_upwards [coeFn_toBastinCoronState_fst (δPos tm) (δNeg tm) _ _,
          Lp.coeFn_smul (Real.exp (lam.re * tm)) x0.ofLp.1,
          coeFn_toBastinCoronState_fst (δPos 0) (δNeg 0) _ _] with y h1 h2 h3
      rw [h1, WithLp.ofLp_smul]
      dsimp only [Prod.smul_def]
      rw [h2, Pi.smul_apply, smul_eq_mul, h3]
      dsimp only [δPos]
      rw [hexp_tm, Complex.re_ofReal_mul]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    · apply Lp.ext
      filter_upwards [coeFn_toBastinCoronState_snd (δPos tm) (δNeg tm) _ _,
          Lp.coeFn_smul (Real.exp (lam.re * tm)) x0.ofLp.2,
          coeFn_toBastinCoronState_snd (δPos 0) (δNeg 0) _ _] with y h1 h2 h3
      rw [h1, WithLp.ofLp_smul]
      dsimp only [Prod.smul_def]
      rw [h2, Pi.smul_apply, smul_eq_mul, h3]
      dsimp only [δNeg]
      rw [hexp_tm, Complex.re_ofReal_mul]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have hnorm_ge : ‖classicalBastinCoronTrajectory hsol 0‖ ≤
      ‖classicalBastinCoronTrajectory hsol tm‖ := by
    rw [htraj_tm, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hlam_re htm_nonneg))
  have hnorm_le := hdec tm htm_nonneg
  have hC_lt_exp : C < Real.exp (γ * tm) := by
    have hgt : C < γ * tm := by
      dsimp [tm]
      have h1 : C * lam.im < (m : ℝ) * (2 * Real.pi * γ) :=
        (div_lt_iff₀ (by positivity)).mp hm
      have h2 : C * lam.im < γ * (2 * Real.pi * (m : ℝ)) := by linarith
      rw [mul_div_assoc', lt_div_iff₀ hlam_im]
      exact h2
    linarith [Real.add_one_le_exp (γ * tm)]
  have hCexp_lt : C * Real.exp (-γ * tm) < 1 := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hC_lt_exp
  have hstrict : C * Real.exp (-γ * tm) * ‖classicalBastinCoronTrajectory hsol 0‖ <
      ‖classicalBastinCoronTrajectory hsol 0‖ := by
    nlinarith
  linarith

/-! ### 2. Instability for `|k| > 1` via Banach Fixed-Point Construction -/

private lemma norm_clog_le_two_mul_norm_sub_one {u : ℂ} (hu : ‖u - 1‖ ≤ 1 / 2) :
    ‖Complex.log u‖ ≤ 2 * ‖u - 1‖ := by
  let B : Set ℂ := Metric.closedBall (1 : ℂ) (1 / 2)
  have hmem : ∀ w ∈ B, 1 / 2 ≤ w.re ∧ w ∈ Complex.slitPlane ∧ 1 / 2 ≤ ‖w‖ := by
    intro w hw
    have hw_dist : ‖w - 1‖ ≤ 1 / 2 := by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hw
    have hre_diff : |(w - 1).re| ≤ 1 / 2 := le_trans (Complex.abs_re_le_norm _) hw_dist
    have hre : 1 / 2 ≤ w.re := by
      have := (abs_le.mp hre_diff).1
      simp only [Complex.sub_re, Complex.one_re] at this
      linarith
    have hslit : w ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
    have hnorm : 1 / 2 ≤ ‖w‖ := le_trans hre (le_trans (le_abs_self _) (Complex.abs_re_le_norm w))
    exact ⟨hre, hslit, hnorm⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.log) (f' := fun w ↦ w⁻¹) (C := (2 : ℝ))
    (fun w hw ↦ (Complex.hasDerivAt_log (hmem w hw).2.1).hasDerivWithinAt)
    (fun w hw ↦ by
      rw [norm_inv]
      have hpos : 0 < ‖w‖ := by linarith [(hmem w hw).2.2]
      exact (inv_le_iff_one_le_mul₀' hpos).mpr (by linarith [(hmem w hw).2.2]))
    (convex_closedBall (1 : ℂ) (1 / 2))
    (Metric.mem_closedBall_self (by norm_num))
    (by simpa [B, Metric.mem_closedBall, dist_eq_norm] using hu)
  simpa [Complex.log_one] using hmvt

private lemma complex_ratio_bounds {a b R₀ : ℝ} {z : ℂ}
    (hR₀ : 0 < R₀) (ha_le : |a| ≤ |b|) (h8b : 8 * |b| ≤ R₀) (hnorm : R₀ ≤ ‖z‖) :
    let w : ℂ := (1 + (a : ℂ) / z) / (1 + (b : ℂ) / z)
    1 / 2 ≤ ‖1 + (a : ℂ) / z‖ ∧ 1 / 2 ≤ ‖1 + (b : ℂ) / z‖ ∧
    1 + (a : ℂ) / z ≠ 0 ∧ 1 + (b : ℂ) / z ≠ 0 ∧
    ‖w - 1‖ ≤ 4 * |b| / R₀ ∧ ‖w - 1‖ ≤ 1 / 2 ∧
    w ∈ Complex.slitPlane ∧ w ≠ 0 := by
  intro w
  have hnorm_pos : 0 < ‖z‖ := lt_of_lt_of_le hR₀ hnorm
  have hna : ‖(a : ℂ) / z‖ ≤ 1 / 8 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_iff₀ hnorm_pos).mpr (by nlinarith)
  have hnb : ‖(b : ℂ) / z‖ ≤ 1 / 8 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact (div_le_iff₀ hnorm_pos).mpr (by nlinarith)
  have h1a : 1 / 2 ≤ ‖1 + (a : ℂ) / z‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 + (a : ℂ) / z‖ + ‖(a : ℂ) / z‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (1 + (a : ℂ) / z) ((a : ℂ) / z)
    rw [norm_one] at htri; linarith
  have h1b : 1 / 2 ≤ ‖1 + (b : ℂ) / z‖ := by
    have htri : ‖(1 : ℂ)‖ ≤ ‖1 + (b : ℂ) / z‖ + ‖(b : ℂ) / z‖ := by
      simpa [add_sub_cancel_right] using norm_sub_le (1 + (b : ℂ) / z) ((b : ℂ) / z)
    rw [norm_one] at htri; linarith
  have h1a_ne : 1 + (a : ℂ) / z ≠ 0 := by intro h; rw [h, norm_zero] at h1a; linarith
  have h1b_ne : 1 + (b : ℂ) / z ≠ 0 := by intro h; rw [h, norm_zero] at h1b; linarith
  have hw_sub : w - 1 = (((a - b : ℝ) : ℂ) / z) / (1 + (b : ℂ) / z) := by
    dsimp only [w]; rw [div_sub_one h1b_ne]; push_cast; ring
  have hw_bound : ‖w - 1‖ ≤ 4 * |b| / R₀ := by
    rw [hw_sub, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs]
    have hab_le : |a - b| ≤ 2 * |b| := by
      have htri : |a - b| ≤ |a| + |b| := abs_sub a b
      linarith
    have hnum : |a - b| / ‖z‖ ≤ 2 * |b| / R₀ :=
      (div_le_div_of_nonneg_right hab_le hnorm_pos.le).trans
        (div_le_div_of_nonneg_left (by positivity) hR₀ hnorm)
    calc |a - b| / ‖z‖ / ‖1 + (b : ℂ) / z‖
        ≤ (2 * |b| / R₀) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) h1b
      _ = 4 * |b| / R₀ := by ring
  have hw_half : ‖w - 1‖ ≤ 1 / 2 := le_trans hw_bound ((div_le_iff₀ hR₀).mpr (by linarith))
  have hw_re : 1 / 2 ≤ w.re := by
    have := (abs_le.mp (le_trans (Complex.abs_re_le_norm _) hw_half)).1
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  have hw_slit : w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith))
  have hw_ne : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at hw_re; linarith
  exact ⟨h1a, h1b, h1a_ne, h1b_ne, hw_bound, hw_half, hw_slit, hw_ne⟩

private lemma fixedPointMap_hasDerivAt_and_bound {a b L M R₀ : ℝ} {z₀ z : ℂ}
    (hL : 0 < L) (hR₀_one : 1 ≤ R₀) (ha_le : |a| ≤ |b|) (h8b : 8 * |b| ≤ R₀)
    (h2C : 2 * (M ^ 2 + 8 * |b| / L) ≤ R₀) (hnorm : R₀ ≤ ‖z‖) :
    let T : ℂ → ℂ := fun ζ ↦
      z₀ + (M : ℂ) ^ 2 / ζ + (1 / (L : ℂ)) * Complex.log ((1 + (a : ℂ) / ζ) / (1 + (b : ℂ) / ζ))
    let d : ℂ := -((M : ℂ) ^ 2 / z ^ 2) + (1 / (L : ℂ)) *
      ((((b - a : ℝ) : ℂ) / z ^ 2) / ((1 + (a : ℂ) / z) * (1 + (b : ℂ) / z)))
    HasDerivAt T d z ∧ ‖d‖ ≤ 1 / 2 := by
  intro T d
  have hR₀ : 0 < R₀ := by linarith
  have hzne : z ≠ 0 := by intro hz0; rw [hz0, norm_zero] at hnorm; linarith
  obtain ⟨h1a, h1b, h1a_ne, h1b_ne, _, _, hw_slit, _⟩ :=
    complex_ratio_bounds hR₀ ha_le h8b hnorm
  have hinv : HasDerivAt (fun ζ : ℂ ↦ ζ⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hzne
  have hterm1 : HasDerivAt (fun ζ : ℂ ↦ z₀ + (M : ℂ) ^ 2 / ζ) (-((M : ℂ) ^ 2 / z ^ 2)) z := by
    have h1 := (hinv.const_mul ((M : ℂ) ^ 2)).const_add z₀
    have hfn : (fun ζ : ℂ ↦ z₀ + (M : ℂ) ^ 2 / ζ) = fun ζ ↦ z₀ + (M : ℂ) ^ 2 * ζ⁻¹ := by
      ext ζ; rw [div_eq_mul_inv]
    rw [hfn]; exact h1.congr_deriv (by ring)
  have hda : HasDerivAt (fun ζ : ℂ ↦ 1 + (a : ℂ) / ζ) (-((a : ℂ) / z ^ 2)) z := by
    have h1 := (hinv.const_mul (a : ℂ)).const_add 1
    have hfn : (fun ζ : ℂ ↦ 1 + (a : ℂ) / ζ) = fun ζ ↦ 1 + (a : ℂ) * ζ⁻¹ := by
      ext ζ; rw [div_eq_mul_inv]
    rw [hfn]; exact h1.congr_deriv (by ring)
  have hdb : HasDerivAt (fun ζ : ℂ ↦ 1 + (b : ℂ) / ζ) (-((b : ℂ) / z ^ 2)) z := by
    have h1 := (hinv.const_mul (b : ℂ)).const_add 1
    have hfn : (fun ζ : ℂ ↦ 1 + (b : ℂ) / ζ) = fun ζ ↦ 1 + (b : ℂ) * ζ⁻¹ := by
      ext ζ; rw [div_eq_mul_inv]
    rw [hfn]; exact h1.congr_deriv (by ring)
  have hdw : HasDerivAt (fun ζ : ℂ ↦ (1 + (a : ℂ) / ζ) / (1 + (b : ℂ) / ζ))
      ((((b - a : ℝ) : ℂ) / z ^ 2) / (1 + (b : ℂ) / z) ^ 2) z :=
    (hda.div hdb h1b_ne).congr_deriv (by field_simp [hzne, h1b_ne]; push_cast; ring)
  have hdlog : HasDerivAt (fun ζ : ℂ ↦ Complex.log ((1 + (a : ℂ) / ζ) / (1 + (b : ℂ) / ζ)))
      ((((b - a : ℝ) : ℂ) / z ^ 2) / ((1 + (a : ℂ) / z) * (1 + (b : ℂ) / z))) z := by
    have hcomp : HasDerivAt (fun ζ : ℂ ↦ Complex.log ((1 + (a : ℂ) / ζ) / (1 + (b : ℂ) / ζ)))
        (((1 + (a : ℂ) / z) / (1 + (b : ℂ) / z))⁻¹ *
          ((((b - a : ℝ) : ℂ) / z ^ 2) / (1 + (b : ℂ) / z) ^ 2)) z := by
      simpa [Function.comp_def] using (Complex.hasDerivAt_log hw_slit).comp z hdw
    exact hcomp.congr_deriv (by field_simp [hzne, h1a_ne, h1b_ne])
  refine ⟨hterm1.add (hdlog.const_mul (1 / (L : ℂ))), ?_⟩
  have hnorm_sq : R₀ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
  have hba_le : |b - a| ≤ 2 * |b| := by
    have htri : |b - a| ≤ |b| + |a| := abs_sub b a
    linarith
  have h1 : ‖-((M : ℂ) ^ 2 / z ^ 2)‖ ≤ M ^ 2 / R₀ ^ 2 := by
    rw [norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact div_le_div_of_nonneg_left (sq_nonneg M) (sq_pos_of_pos hR₀) hnorm_sq
  have h2 : ‖(1 / (L : ℂ)) *
      ((((b - a : ℝ) : ℂ) / z ^ 2) / ((1 + (a : ℂ) / z) * (1 + (b : ℂ) / z)))‖ ≤
      8 * |b| / (L * R₀ ^ 2) := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
      norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul]
    have hden_ge : 1 / 4 ≤ ‖1 + (a : ℂ) / z‖ * ‖1 + (b : ℂ) / z‖ := by nlinarith
    have hfrac : |b - a| / ‖z‖ ^ 2 ≤ 2 * |b| / R₀ ^ 2 :=
      (div_le_div_of_nonneg_right hba_le (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hR₀) hnorm_sq)
    have hq : |b - a| / ‖z‖ ^ 2 / (‖1 + (a : ℂ) / z‖ * ‖1 + (b : ℂ) / z‖) ≤
        (2 * |b| / R₀ ^ 2) / (1 / 4) :=
      div_le_div₀ (by positivity) hfrac (by norm_num) hden_ge
    calc 1 / L * (|b - a| / ‖z‖ ^ 2 / (‖1 + (a : ℂ) / z‖ * ‖1 + (b : ℂ) / z‖))
        ≤ 1 / L * ((2 * |b| / R₀ ^ 2) / (1 / 4)) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 8 * |b| / (L * R₀ ^ 2) := by ring
  have hsum_le : M ^ 2 / R₀ ^ 2 + 8 * |b| / (L * R₀ ^ 2) ≤ 1 / 2 := by
    have heq : M ^ 2 / R₀ ^ 2 + 8 * |b| / (L * R₀ ^ 2) = (M ^ 2 + 8 * |b| / L) / R₀ ^ 2 := by
      field_simp [hL.ne', hR₀.ne']
    rw [heq]
    have hR₀_sq : R₀ ≤ R₀ ^ 2 := by nlinarith
    exact (div_le_iff₀ (sq_pos_of_pos hR₀)).mpr (by nlinarith)
  exact le_trans (norm_add_le _ _) (le_trans (add_le_add h1 h2) hsum_le)

private lemma complex_eigenvalue_spectral_signs {M σ₀ R₀ : ℝ} {z : ℂ}
    (hσ₀ : 0 < σ₀) (hre_lo : σ₀ / 2 ≤ z.re) (hre_hi : z.re ≤ 3 * σ₀ / 2)
    (him_lo : R₀ ≤ z.im) (hR₀_2σ : 2 * σ₀ ≤ R₀) (hR₀_M : |M| < R₀) :
    z ≠ 0 ∧ 0 ≤ ((z + (M : ℂ) ^ 2 / z) / 2).re ∧
      0 < ((z + (M : ℂ) ^ 2 / z) / 2).im ∧ ((M : ℂ) ^ 2 - z ^ 2).re ≠ 0 := by
  have hR₀_pos : 0 < R₀ := lt_of_le_of_lt (abs_nonneg M) hR₀_M
  have hnorm : R₀ ≤ ‖z‖ := le_trans him_lo (le_trans (le_abs_self _) (Complex.abs_im_le_norm z))
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; linarith
  have hnormSq_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz_ne
  have hnormSq_ge : R₀ ^ 2 ≤ Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith
  have hre_nonneg : 0 ≤ ((z + (M : ℂ) ^ 2 / z) / 2).re := by
    have hdiv : ((M : ℂ) ^ 2 / z).re = M ^ 2 * z.re / Complex.normSq z := by
      rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
      simp [sq]; ring
    simp only [Complex.div_ofNat_re, Complex.add_re, hdiv]
    have : 0 ≤ M ^ 2 * z.re / Complex.normSq z :=
      div_nonneg (mul_nonneg (sq_nonneg M) (by linarith)) hnormSq_pos.le
    linarith
  have him_pos : 0 < ((z + (M : ℂ) ^ 2 / z) / 2).im := by
    have hdiv : ((M : ℂ) ^ 2 / z).im = -(M ^ 2 * z.im / Complex.normSq z) := by
      rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_re, Complex.inv_im]
      simp [sq]; ring
    simp only [Complex.div_ofNat_im, Complex.add_im, hdiv]
    have hM2_lt : M ^ 2 < Complex.normSq z := by
      have : M ^ 2 < R₀ ^ 2 := by rw [← sq_abs M]; nlinarith [abs_nonneg M]
      linarith
    have hfrac_lt : M ^ 2 / Complex.normSq z < 1 := (div_lt_one hnormSq_pos).mpr hM2_lt
    have h1 : M ^ 2 * z.im / Complex.normSq z = (M ^ 2 / Complex.normSq z) * z.im := by ring
    rw [h1]
    have hz_im_pos : 0 < z.im := by linarith
    nlinarith
  have hndeg : ((M : ℂ) ^ 2 - z ^ 2).re ≠ 0 := by
    have hre_eq : ((M : ℂ) ^ 2 - z ^ 2).re = M ^ 2 + z.im ^ 2 - z.re ^ 2 := by
      simp [sq]; ring
    rw [hre_eq]
    have hre_lt_im : z.re < z.im := by linarith
    have : z.re ^ 2 < z.im ^ 2 := by nlinarith
    nlinarith [sq_nonneg M]
  exact ⟨hz_ne, hre_nonneg, him_pos, hndeg⟩

/-- For any $L > 0$, $\mathcal{M} \in \mathbb{R}$, and feedback gain $|k| > 1$, the closed-loop
Bastin--Coron system is not exponentially stable. -/
theorem bastinCoron_unstable_of_one_lt_abs {L M k : ℝ} (hL : 0 < L) (hk : 1 < |k|) :
    ¬ IsExponentiallyStableBastinCoron hL M k := by
  by_cases hM : M = 0
  · subst hM
    exact bastinCoron_zero_source_unstable_of_abs_ge_one hL hk.le
  have hM_abs_pos : 0 < |M| := abs_pos.mpr hM
  have hk_ne : k ≠ 0 := by intro hk0; rw [hk0, abs_zero] at hk; linarith
  have hσ₀_pos : 0 < Real.log |k| / L := div_pos (Real.log_pos hk) hL
  set σ₀ : ℝ := Real.log |k| / L
  set r : ℝ := σ₀ / 2 with hr_def
  have hr_pos : 0 < r := half_pos hσ₀_pos
  set a : ℝ := M / k
  set b : ℝ := k * M
  have hb_pos : 0 < |b| := by
    dsimp [b]; rw [abs_mul]; exact mul_pos (by linarith) hM_abs_pos
  have ha_le_b : |a| ≤ |b| := by
    dsimp [a, b]
    rw [abs_div, abs_mul, div_le_iff₀ (by linarith : 0 < |k|)]
    have h1 : |M| ≤ |k| * |M| := le_mul_of_one_le_left hM_abs_pos.le hk.le
    nlinarith [hM_abs_pos]
  set C₀ : ℝ := M ^ 2 + 8 * |b| / L
  set R₀ : ℝ := max 1 (max (8 * |b|) (max (2 * σ₀) (max (2 * C₀) (2 * C₀ / r))))
  have hR₀_ge_one : 1 ≤ R₀ := le_max_left _ _
  have hR₀_pos : 0 < R₀ := by linarith
  have hR₀_ge_8b : 8 * |b| ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR₀_ge_2σ : 2 * σ₀ ≤ R₀ :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hR₀_ge_2C : 2 * C₀ ≤ R₀ :=
    le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hR₀_ge_2Cr : 2 * C₀ / r ≤ R₀ :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  obtain ⟨n, hn⟩ := exists_nat_gt ((R₀ + r) * L / (2 * Real.pi))
  let mω : ℝ := if 0 < k then (2 * (n : ℝ)) else (2 * (n : ℝ) + 1)
  let ω : ℝ := mω * Real.pi / L
  have hω_gt : R₀ + r < ω := by
    have h1 : (R₀ + r) * L < (n : ℝ) * (2 * Real.pi) :=
      (div_lt_iff₀ (by positivity)).mp hn
    have hmω_ge : 2 * (n : ℝ) ≤ mω := by dsimp [mω]; split_ifs <;> linarith
    exact (lt_div_iff₀ hL).mpr (by nlinarith [Real.pi_pos])
  let z₀ : ℂ := ⟨σ₀, ω⟩
  let s : Set ℂ := Metric.closedBall z₀ r
  have hz₀_exp : Complex.exp ((L : ℂ) * z₀) = (k : ℂ) := by
    have hsplit : (L : ℂ) * z₀ =
        ((Real.log |k| : ℝ) : ℂ) + ((mω * Real.pi : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp only [z₀, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero]
        dsimp only [σ₀]; field_simp [hL.ne']
      · simp only [z₀, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add]
        dsimp only [ω]; field_simp [hL.ne']
    rw [hsplit, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
    dsimp [mω]
    split_ifs with hkpos
    · rw [abs_of_pos hkpos]
      have h2n : (((2 * (n : ℝ)) * Real.pi : ℝ) : ℂ) * Complex.I =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [h2n, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
    · have hkneg : k < 0 := lt_of_le_of_ne (le_of_not_gt hkpos) hk_ne
      rw [abs_of_neg hkneg]
      have h2n1 : (((2 * (n : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [h2n1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
        Complex.exp_pi_mul_I]
      push_cast; ring
  have hs_bounds : ∀ z ∈ s,
      σ₀ / 2 ≤ z.re ∧ z.re ≤ 3 * σ₀ / 2 ∧ R₀ ≤ z.im ∧ R₀ ≤ ‖z‖ := by
    intro z hz
    have hdist : ‖z - z₀‖ ≤ r := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hz
    have hre_diff : |(z - z₀).re| ≤ r := le_trans (Complex.abs_re_le_norm _) hdist
    have him_diff : |(z - z₀).im| ≤ r := le_trans (Complex.abs_im_le_norm _) hdist
    have hre_lo : σ₀ / 2 ≤ z.re := by
      have := (abs_le.mp hre_diff).1
      simp only [z₀, Complex.sub_re] at this
      linarith [hr_def]
    have hre_hi : z.re ≤ 3 * σ₀ / 2 := by
      have := (abs_le.mp hre_diff).2
      simp only [z₀, Complex.sub_re] at this
      linarith [hr_def]
    have him_lo : R₀ ≤ z.im := by
      have := (abs_le.mp him_diff).1
      simp only [z₀, Complex.sub_im] at this
      linarith
    have hnorm : R₀ ≤ ‖z‖ := le_trans him_lo (le_trans (le_abs_self _) (Complex.abs_im_le_norm z))
    exact ⟨hre_lo, hre_hi, him_lo, hnorm⟩
  let w : ℂ → ℂ := fun z ↦ (1 + (a : ℂ) / z) / (1 + (b : ℂ) / z)
  let T : ℂ → ℂ := fun z ↦ z₀ + (M : ℂ) ^ 2 / z + (1 / (L : ℂ)) * Complex.log (w z)
  have hT_lip : ∀ z₁ ∈ s, ∀ z₂ ∈ s, ‖T z₁ - T z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun z ↦ -((M : ℂ) ^ 2 / z ^ 2) + (1 / (L : ℂ)) *
        ((((b - a : ℝ) : ℂ) / z ^ 2) / ((1 + (a : ℂ) / z) * (1 + (b : ℂ) / z))))
      (fun z hz ↦ (fixedPointMap_hasDerivAt_and_bound (z₀ := z₀) hL hR₀_ge_one ha_le_b hR₀_ge_8b
        hR₀_ge_2C (hs_bounds z hz).2.2.2).1.hasDerivWithinAt)
      (fun z hz ↦ (fixedPointMap_hasDerivAt_and_bound (z₀ := z₀) hL hR₀_ge_one ha_le_b hR₀_ge_8b
        hR₀_ge_2C (hs_bounds z hz).2.2.2).2)
      (convex_closedBall z₀ r) hz₂ hz₁
  have hz₀_mem : z₀ ∈ s := Metric.mem_closedBall_self hr_pos.le
  have hT_z₀ : ‖T z₀ - z₀‖ ≤ r / 2 := by
    have hnorm0 : R₀ ≤ ‖z₀‖ := (hs_bounds z₀ hz₀_mem).2.2.2
    obtain ⟨_, _, _, _, hw0_b, hw0_h, _, _⟩ :=
      complex_ratio_bounds hR₀_pos ha_le_b hR₀_ge_8b hnorm0
    have hsub : T z₀ - z₀ = (M : ℂ) ^ 2 / z₀ + (1 / (L : ℂ)) * Complex.log (w z₀) := by
      dsimp only [T]; ring
    rw [hsub]
    have h1 : ‖(M : ℂ) ^ 2 / z₀‖ ≤ M ^ 2 / R₀ := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      exact div_le_div_of_nonneg_left (sq_nonneg M) hR₀_pos hnorm0
    have h2 : ‖(1 / (L : ℂ)) * Complex.log (w z₀)‖ ≤ 8 * |b| / (L * R₀) := by
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
      have hlog := norm_clog_le_two_mul_norm_sub_one hw0_h
      calc 1 / L * ‖Complex.log (w z₀)‖
          ≤ 1 / L * (2 * ‖w z₀ - 1‖) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ ≤ 1 / L * (2 * (4 * |b| / R₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw0_b (by norm_num))
              (by positivity)
        _ = 8 * |b| / (L * R₀) := by ring
    have hsum_le : M ^ 2 / R₀ + 8 * |b| / (L * R₀) ≤ r / 2 := by
      have heq : M ^ 2 / R₀ + 8 * |b| / (L * R₀) = C₀ / R₀ := by
        dsimp [C₀]; field_simp [hL.ne', hR₀_pos.ne']
      rw [heq]
      have hC_le : 2 * C₀ ≤ r * R₀ :=
        ((div_le_iff₀ hr_pos).mp hR₀_ge_2Cr).trans_eq (mul_comm R₀ r)
      exact (div_le_iff₀ hR₀_pos).mpr (by linarith)
    exact le_trans (norm_add_le _ _) (le_trans (add_le_add h1 h2) hsum_le)
  have hmaps : MapsTo T s s := by
    intro z hz
    have hdist : ‖z - z₀‖ ≤ r := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hz
    change dist (T z) z₀ ≤ r
    rw [dist_eq_norm]
    calc ‖T z - z₀‖ = ‖(T z - T z₀) + (T z₀ - z₀)‖ := by ring_nf
      _ ≤ ‖T z - T z₀‖ + ‖T z₀ - z₀‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖z - z₀‖ + r / 2 := add_le_add (hT_lip z hz z₀ hz₀_mem) hT_z₀
      _ ≤ (1 / 2) * r + r / 2 := by linarith
      _ = r := by ring
  have hcontr : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict T s s) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    rintro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    change dist (T z₁) (T z₂) ≤ ((1 / 2 : ℝ≥0) : ℝ) * dist z₁ z₂
    simpa [dist_eq_norm] using hT_lip z₁ hz₁ z₂ hz₂
  obtain ⟨z, hz_mem, hz_fix, -, -⟩ :=
    hcontr.exists_fixedPoint' (Metric.isClosed_closedBall.isComplete) hmaps hz₀_mem
      (edist_ne_top z₀ (T z₀))
  obtain ⟨hz_re_lo, hz_re_hi, hz_im_lo, hz_norm⟩ := hs_bounds z hz_mem
  obtain ⟨_, _, _, h1b_ne, _, _, _, hw_ne⟩ :=
    complex_ratio_bounds hR₀_pos ha_le_b hR₀_ge_8b hz_norm
  have hM_lt_R₀ : |M| < R₀ := by
    have : |M| < |b| := by dsimp [b]; rw [abs_mul]; nlinarith [hM_abs_pos]
    linarith
  obtain ⟨hz_ne, hre_nonneg, him_pos, hndeg⟩ :=
    complex_eigenvalue_spectral_signs hσ₀_pos hz_re_lo hz_re_hi hz_im_lo hR₀_ge_2σ hM_lt_R₀
  have hchar : (z + (k : ℂ) * (M : ℂ)) * Complex.exp ((z - (M : ℂ) ^ 2 / z) * (L : ℂ)) =
      (M : ℂ) + (k : ℂ) * z := by
    have hTz : T z = z := hz_fix
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
    have harg : (z - (M : ℂ) ^ 2 / z) * (L : ℂ) = (L : ℂ) * z₀ + Complex.log (w z) := by
      have h1 : z - (M : ℂ) ^ 2 / z = z₀ + (1 / (L : ℂ)) * Complex.log (w z) := by
        dsimp only [T] at hTz; linear_combination -hTz
      rw [h1]; field_simp [hL_ne]
    have hexp : Complex.exp ((z - (M : ℂ) ^ 2 / z) * (L : ℂ)) = (k : ℂ) * w z := by
      rw [harg, Complex.exp_add, hz₀_exp, Complex.exp_log hw_ne]
    rw [hexp]
    dsimp only [w, a, b]
    have hk_ne_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk_ne
    have hzb_ne : z + (k : ℂ) * (M : ℂ) ≠ 0 := by
      intro h0
      apply h1b_ne
      have : 1 + ((k * M : ℝ) : ℂ) / z = (z + (k : ℂ) * (M : ℂ)) / z := by
        push_cast; field_simp [hz_ne]
      rw [this, h0, zero_div]
    push_cast
    field_simp [hz_ne, hk_ne_c, hzb_ne]
    ring
  exact complex_eigenmode_unstable hL hz_ne hchar hre_nonneg him_pos hndeg

/-! ### 3. Instability for `|k| = 1` via Purely Imaginary High-Frequency Modes -/

/-- For any $L > 0$, $\mathcal{M} \in \mathbb{R}$, and feedback gain $|k| = 1$, the closed-loop
Bastin--Coron system is not exponentially stable. -/
theorem bastinCoron_unstable_of_abs_eq_one {L M k : ℝ} (hL : 0 < L) (hk : |k| = 1) :
    ¬ IsExponentiallyStableBastinCoron hL M k := by
  have hk_cases : k = 1 ∨ k = -1 := abs_eq (by norm_num) |>.mp hk
  have hk_sq : k ^ 2 = 1 := by rcases hk_cases with rfl | rfl <;> norm_num
  obtain ⟨n, hn⟩ := exists_nat_gt (|M| * L / Real.pi)
  let c : ℝ := if k = 1 then (n + 1 : ℝ) * Real.pi else ((n : ℝ) + 1 / 2) * Real.pi
  let μ₀ : ℝ := c / L
  have hμ₀_gt : |M| < μ₀ := by
    have h1 : |M| * L < (n : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hn
    have hc_gt : (n : ℝ) * Real.pi < c := by
      dsimp [c]; split_ifs <;> nlinarith [Real.pi_pos]
    exact (lt_div_iff₀ hL).mpr (lt_trans h1 hc_gt)
  have hμ₀_pos : 0 < μ₀ := lt_of_le_of_lt (abs_nonneg M) hμ₀_gt
  have hsub_pos : 0 < μ₀ ^ 2 - M ^ 2 := by
    have : M ^ 2 < μ₀ ^ 2 := by rw [← sq_abs M]; nlinarith [abs_nonneg M]
    linarith
  let β : ℝ := Real.sqrt (μ₀ ^ 2 - M ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hsub_pos
  have hβ_sq : β ^ 2 = μ₀ ^ 2 - M ^ 2 := Real.sq_sqrt hsub_pos.le
  let z : ℂ := Complex.I * ((β + μ₀ : ℝ) : ℂ)
  have hβμ_pos : 0 < β + μ₀ := add_pos hβ_pos hμ₀_pos
  have hz_ne : z ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hβμ_pos.ne')
  have hM2_div_z : (M : ℂ) ^ 2 / z = Complex.I * ((β - μ₀ : ℝ) : ℂ) := by
    rw [div_eq_iff hz_ne]
    dsimp only [z]
    have hsq_c : ((β : ℂ) ^ 2) = (μ₀ : ℂ) ^ 2 - (M : ℂ) ^ 2 := by exact_mod_cast hβ_sq
    push_cast
    calc (M : ℂ) ^ 2 = (μ₀ : ℂ) ^ 2 - (β : ℂ) ^ 2 := by linear_combination hsq_c
      _ = Complex.I * ((β : ℂ) - (μ₀ : ℂ)) * (Complex.I * ((β : ℂ) + (μ₀ : ℂ))) := by
          linear_combination -(((β : ℂ) - (μ₀ : ℂ)) * ((β : ℂ) + (μ₀ : ℂ))) * Complex.I_sq
  have hlam : (z + (M : ℂ) ^ 2 / z) / 2 = Complex.I * (β : ℂ) := by
    rw [hM2_div_z]; dsimp only [z]; push_cast; ring
  have hdiff : z - (M : ℂ) ^ 2 / z = Complex.I * (2 * (μ₀ : ℂ)) := by
    rw [hM2_div_z]; dsimp only [z]; push_cast; ring
  have hexp_eq : Complex.exp ((z - (M : ℂ) ^ 2 / z) * (L : ℂ)) = (k : ℂ) := by
    rw [hdiff]
    have h2μL : Complex.I * (2 * (μ₀ : ℂ)) * (L : ℂ) = ((2 * c : ℝ) : ℂ) * Complex.I := by
      dsimp [μ₀]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
    rw [h2μL]
    rcases hk_cases with rfl | rfl
    · have hc1 : ((2 * c : ℝ) : ℂ) * Complex.I =
          ((n + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        dsimp [c]; simp only [↓reduceIte]; push_cast; ring
      rw [hc1, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]; norm_num
    · have hc2 : ((2 * c : ℝ) : ℂ) * Complex.I =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
        dsimp [c]; norm_num; ring
      rw [hc2, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
        Complex.exp_pi_mul_I]; norm_num
  have hchar : (z + (k : ℂ) * (M : ℂ)) * Complex.exp ((z - (M : ℂ) ^ 2 / z) * (L : ℂ)) =
      (M : ℂ) + (k : ℂ) * z := by
    rw [hexp_eq]
    have hk_sq_c : (k : ℂ) ^ 2 = 1 := by exact_mod_cast hk_sq
    linear_combination (M : ℂ) * hk_sq_c
  have hre : 0 ≤ ((z + (M : ℂ) ^ 2 / z) / 2).re := by rw [hlam]; simp
  have him : 0 < ((z + (M : ℂ) ^ 2 / z) / 2).im := by rw [hlam]; simpa using hβ_pos
  have hndeg : ((M : ℂ) ^ 2 - z ^ 2).re ≠ 0 := by
    have hre_eq : ((M : ℂ) ^ 2 - z ^ 2).re = M ^ 2 + (β + μ₀) ^ 2 := by
      dsimp only [z]
      simp [sq]
    rw [hre_eq]
    nlinarith [sq_nonneg M, sq_pos_of_pos hβμ_pos]
  exact complex_eigenmode_unstable hL hz_ne hchar hre him hndeg

/-! ### 4. Necessity of `|k| < 1` and Unrestricted Proposition 1 -/

/-- Exponential stability of the closed-loop Bastin--Coron system necessarily implies $|k| < 1$,
for every source strength $\mathcal{M} \in \mathbb{R}$ and domain length $L > 0$. -/
theorem bastinCoron_abs_lt_one_of_exponentiallyStable {L M k : ℝ} {hL : 0 < L}
    (hstab : IsExponentiallyStableBastinCoron hL M k) :
    |k| < 1 := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact bastinCoron_unstable_of_abs_eq_one hL heq.symm hstab
  · exact bastinCoron_unstable_of_one_lt_abs hL hlt hstab

/-- If $\mathcal{M} > 0$, $L > 0$, and $\mathcal{M} L \ge \pi$, then no feedback gain
$k \in \mathbb{R}$ can exponentially stabilize the closed-loop Bastin--Coron system. -/
theorem bastinCoron_non_stabilizable_of_large_source {L M : ℝ}
    (hL : 0 < L) (hM : 0 < M) (hML : Real.pi ≤ M * L) (k : ℝ) :
    ¬ IsExponentiallyStableBastinCoron hL M k := by
  by_cases hk : |k| ≤ 1
  · exact bastinCoron_non_stabilizable_of_large_source_Icc hL hM hML (abs_le.mp hk)
  · exact bastinCoron_unstable_of_one_lt_abs hL (lt_of_not_ge hk)

end HyperbolicBalance
end arxiv_2410_00671
end Papers
