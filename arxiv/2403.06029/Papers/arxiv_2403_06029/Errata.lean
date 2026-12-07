module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Lihong Feng, Peter Benner,
   "Estimates of the Kolmogorov n-width for nonlinear transformations with application to
   distributed-parameter control systems", arXiv:2403.06029 (v2),
   https://arxiv.org/abs/2403.06029, DOI: https://doi.org/10.1109/LCSYS.2024.3418314. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06029.AffineWidth
public import Papers.arxiv_2403_06029.BeamOperators
public import Papers.arxiv_2403_06029.VolterraKernels
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Semigroups.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Semigroups.GrowthBound

/-!
# Counterexamples for Source Discrepancies in `arXiv:2403.06029v2`

This module provides compiling Lean 4 counterexamples on genuine carriers for the two source
discrepancies in Alexander Zuyev, Lihong Feng, and Peter Benner, *Estimates of the Kolmogorov
n-width for nonlinear transformations with application to distributed-parameter control systems*
(`Kolmogorov-width-preprint_1_.tex`, `arXiv:2403.06029v2`):

1. **Strict open-neighborhood inclusion in Lemma 4 (`lem4`, lines 196–227) when $\pi_0 = 0$**:
   For $\pi(x) = \ell_0 + \pi_0(x) + F(x)$ with $X = Y = \mathbb{R}$, $\ell_0 = 0$, $\pi_0 = 0$,
   $F(x) = 1$, $X_0 = \mathbb{R}$, $W = \{0\} \in \mathrm{Aff}_0(\mathbb{R})$, and $r_1 = 1$,
   the radius $r_2 = r_1 \|\pi_0\| + \sup_{x \in X_0} \|F(x)\| = 1$ gives $W_y = \{0\}$ and
   $0 \in B_{r_1}(W) \cap X_0$, yet $\pi(0) = 1 \notin B_{r_2}(W_y)$ because
   `Metric.thickening` uses strict inequality `< r_2` (`lem4_strict_inclusion_false_of_pi0_zero`).
2. **Operator norm $\|B\| = \|\mu\|_{L^2(0, 1)}$ (Section 6, line 646) and Corollary 2
   (`dn_schrodinger`, lines 657–664) on $H = L^2((0, 1); \mathbb{C})$**:
   - For $\mu(z) = z^{-1/4} \in L^2(0, 1) \setminus L^\infty(0, 1)$, the multiplication operator
     $(B\phi)(z) = i\,\mu(z)\,\phi(z)$ is unbounded on $H$
     (`schrodinger_unbounded_mul_of_memLp_two`).
   - For the smooth ground-state dipolar moment $\mu(z) = \sqrt{2}\sin(\pi z) \in
     C^\infty([0, 1]) \cap H^3_{(0)}(0, 1)$ with $\|\mu\|_{L^2(0, 1)} = 1$, the first eigenfunction
     $\phi_1 = \mu \in H$ satisfies $\|\phi_1\|_H = 1$ and $\|B\phi_1\|_H = \sqrt{3/2} > 1$, so
     $\|B\| > \|\mu\|_{L^2(0, 1)}$ (`schrodinger_opNorm_gt_L2Norm`).
   - With the same $\mu(z) = \sqrt{2}\sin(\pi z)$, $\phi_0 = \phi_1$, $r = 1$, $T = 10^{-4}$, and
     $K = \{u_+, u_-\} \subseteq L^2(0, T)$ where $u_\pm(t) = \pm 1/\sqrt{T}$, the reachable-set
     width $d_0(\mathcal{R}_T(\phi_0))_H$ strictly exceeds the Corollary 2 upper bound obtained by
     substituting $\|\mu\|_{L^2(0, 1)} = 1$ for $\|B\|$
     (`corollary2_dn_schrodinger_false_with_L2Norm`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_06029

open MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Counterexample to Strict Inclusion in Lemma 4 (`lem4`) when $\pi_0 = 0$ -/

section Lemma4Counterexample

/-- Nonlinear map $\pi(x) = 0 + 0(x) + 1$ on $X = Y = \mathbb{R}$ witnessing failure of the
strict open-neighborhood inclusion in Lemma 4 (`lem4`) when $\pi_0 = 0$. -/
noncomputable def lem4CounterexamplePi (x : ℝ) : ℝ :=
  0 + (0 : ℝ →L[ℝ] ℝ) x + 1

/-- Zero-dimensional affine subspace $W = \{0\} \in \mathrm{Aff}_0(\mathbb{R})$. -/
def lem4CounterexampleW : AffineSubspace ℝ ℝ :=
  ({(0 : ℝ)} : AffineSubspace ℝ ℝ)

/-- Image affine subspace $W_y = \ell_0 + \pi_0(W) = \{0\} \in \mathrm{Aff}_0(\mathbb{R})$. -/
def lem4CounterexampleWy : AffineSubspace ℝ ℝ :=
  ({(0 : ℝ)} : AffineSubspace ℝ ℝ)

/-- Radius $r_2 = r_1 \|\pi_0\| + \sup_{x \in X_0} \|F(x)\|$ for $r_1 = 1$, $\pi_0 = 0$,
$F(x) = 1$, and $X_0 = \mathbb{R}$. -/
noncomputable def lem4CounterexampleR2 : ℝ :=
  1 * ‖(0 : ℝ →L[ℝ] ℝ)‖ + sSup ((fun _ : ℝ ↦ ‖(1 : ℝ)‖) '' Set.univ)

theorem isAffineSubspaceOfRankLe_lem4CounterexampleW :
    IsAffineSubspaceOfRankLe ℝ ℝ 0 lem4CounterexampleW := by
  refine ⟨⟨0, AffineSubspace.mem_singleton 0⟩, ?_⟩
  rw [lem4CounterexampleW, AffineSubspace.direction_singleton, rank_bot]
  simp

theorem lem4CounterexampleR2_eq_one : lem4CounterexampleR2 = 1 := by
  have himg : ((fun _ : ℝ ↦ ‖(1 : ℝ)‖) '' Set.univ) = {1} := by
    ext y
    simp
  rw [lem4CounterexampleR2, norm_zero, mul_zero, zero_add, himg, csSup_singleton]

theorem zero_mem_thickening_lem4CounterexampleW :
    (0 : ℝ) ∈ Metric.thickening 1 (lem4CounterexampleW : Set ℝ) ∩ Set.univ := by
  refine ⟨?_, Set.mem_univ 0⟩
  rw [Metric.mem_thickening_iff_infEDist_lt]
  have hmem : (0 : ℝ) ∈ (lem4CounterexampleW : Set ℝ) := by simp [lem4CounterexampleW]
  rw [Metric.infEDist_zero_of_mem hmem]
  simp

theorem lem4CounterexamplePi_zero_notMem_thickening :
    lem4CounterexamplePi 0 ∉
      Metric.thickening lem4CounterexampleR2 (lem4CounterexampleWy : Set ℝ) := by
  rw [lem4CounterexampleR2_eq_one, Metric.mem_thickening_iff_infEDist_lt]
  have hval : lem4CounterexamplePi 0 = 1 := by simp [lem4CounterexamplePi]
  have hcoe : (lem4CounterexampleWy : Set ℝ) = {0} := by simp [lem4CounterexampleWy]
  rw [hval, hcoe, Metric.infEDist_singleton, edist_dist, Real.dist_eq, sub_zero, abs_one,
    ENNReal.ofReal_one]
  exact lt_irrefl 1

/-- Counterexample to Lemma 4 (`lem4`, lines 196–227) when $\pi_0 = 0$: with $X = Y = \mathbb{R}$,
$\ell_0 = 0$, $\pi_0 = 0$, $F(x) = 1$, $X_0 = \mathbb{R}$,
$W = \{0\} \in \mathrm{Aff}_0(\mathbb{R})$, and $r_1 = 1$, we have $r_2 = 1$ and $W_y = \{0\}$, yet
$\pi(B_{r_1}(W) \cap X_0) \not\subseteq B_{r_2}(W_y)$ because $\pi(0) = 1$ lies on the boundary
of the open thickening `Metric.thickening 1 {0}`. -/
theorem lem4_strict_inclusion_false_of_pi0_zero :
    ¬ (lem4CounterexamplePi '' (Metric.thickening 1 (lem4CounterexampleW : Set ℝ) ∩ Set.univ) ⊆
      Metric.thickening lem4CounterexampleR2 (lem4CounterexampleWy : Set ℝ)) := by
  intro hsub
  exact lem4CounterexamplePi_zero_notMem_thickening
    (hsub ⟨0, zero_mem_thickening_lem4CounterexampleW, rfl⟩)

end Lemma4Counterexample

/-! ### 2. Counterexamples for Section 6 (`schrodinger`) and Corollary 2 (`dn_schrodinger`) -/

section SchrodingerCounterexamples

/-- The complex state Hilbert space $H = L^2((0, 1); \mathbb{C})$ of Section 6. -/
noncomputable abbrev SchrodingerH := Lp ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))

/-- Dipolar moment $\mu(z) = z^{-1/4}$ on $(0, 1)$, belonging to $L^2(0, 1)$ but not
$L^\infty(0, 1)$. -/
noncomputable def schrodingerUnboundedMu (z : ℝ) : ℝ :=
  z ^ (-(1 / 4 : ℝ))

/-- $\mu(z) = z^{-1/4}$ belongs to $L^2(0, 1)$ since $\int_0^1 z^{-1/2}\,dz = 2 < \infty$. -/
theorem memLp_schrodingerUnboundedMu :
    MemLp schrodingerUnboundedMu 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have haesm : AEStronglyMeasurable schrodingerUnboundedMu (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (measurable_id.pow_const _).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq haesm]
  have hint_rpow : IntegrableOn (fun z : ℝ ↦ z ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 1) volume :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).1.mono_set
      Set.Ioo_subset_Ioc_self
  refine hint_rpow.congr_fun (fun z hz ↦ ?_) measurableSet_Ioo
  dsimp only
  have hz_pos : 0 < z := hz.1
  rw [schrodingerUnboundedMu, ← Real.rpow_natCast, ← Real.rpow_mul hz_pos.le]
  norm_num

/-- **Unboundedness of $B\phi = i\mu\phi$ for $\mu \in L^2(0, 1) \setminus L^\infty(0, 1)$**:
for $\mu(z) = z^{-1/4} \in L^2(0, 1)$ and every $C \ge 0$, there exists a unit vector
$\phi \in L^2((0, 1); \mathbb{C})$ supported on $(0, \delta)$ whose product
$z \mapsto i\,\mu(z)\,\phi(z)$ has $L^2(0, 1)$ seminorm strictly greater than `ENNReal.ofReal C`. -/
theorem schrodinger_unbounded_mul_of_memLp_two (C : ℝ) (hC : 0 ≤ C) :
    ∃ φ : SchrodingerH, ‖φ‖ = 1 ∧
      ENNReal.ofReal C <
        eLpNorm (fun z ↦ Complex.I * (schrodingerUnboundedMu z : ℂ) * (φ : ℝ → ℂ) z) 2
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  let A : ℝ := C + 2
  have hA_pos : 0 < A := by positivity
  let δ : ℝ := (A ^ 4)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr (pow_pos hA_pos 4)
  have hδ_lt_one : δ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by decide))
  let s : Set ℝ := Set.Ioo 0 δ
  have hs_meas : MeasurableSet s := measurableSet_Ioo
  have hμs_eq : (volume.restrict (Set.Ioo (0 : ℝ) 1)) s = ENNReal.ofReal δ := by
    rw [Measure.restrict_apply hs_meas,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_right hδ_lt_one.le),
      Real.volume_Ioo, sub_zero]
  have hμs_ne_top : (volume.restrict (Set.Ioo (0 : ℝ) 1)) s ≠ ⊤ := by
    rw [hμs_eq]; exact ENNReal.ofReal_ne_top
  let c : ℂ := ((Real.sqrt δ)⁻¹ : ℂ)
  let φ : SchrodingerH := indicatorConstLp 2 hs_meas hμs_ne_top c
  refine ⟨φ, ?_, ?_⟩
  · rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    have hc_norm : ‖c‖ = (Real.sqrt δ)⁻¹ := by simp [c, abs_of_pos (Real.sqrt_pos.mpr hδ_pos)]
    have hreal_s : (volume.restrict (Set.Ioo (0 : ℝ) 1)).real s = δ := by
      simp [Measure.real, hμs_eq, ENNReal.toReal_ofReal hδ_pos.le]
    rw [hc_norm, hreal_s, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (Real.rpow_pos_of_pos hδ_pos _).ne'
  · let g : ℝ → ℝ := s.indicator fun _ ↦ (C + 1) * (Real.sqrt δ)⁻¹
    have hmono : eLpNorm g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
        eLpNorm (fun z ↦ Complex.I * (schrodingerUnboundedMu z : ℂ) * (φ : ℝ → ℂ) z) 2
          (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
      have hg_aesm : AEStronglyMeasurable g (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
        (measurable_const.indicator hs_meas).aestronglyMeasurable
      refine eLpNorm_mono_ae hg_aesm ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs_meas) (hμs := hμs_ne_top) (c := c)]
        with z hz
      rw [hz]
      by_cases hzs : z ∈ s
      · simp only [g, Set.indicator_of_mem hzs, c, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, norm_inv]
        have hsqrt_inv_nn : 0 ≤ (Real.sqrt δ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg δ)
        rw [schrodingerUnboundedMu, abs_of_pos (Real.rpow_pos_of_pos hzs.1 _),
          abs_of_nonneg (Real.sqrt_nonneg δ), abs_of_nonneg (by linarith)]
        have hmu_gt : C + 1 ≤ schrodingerUnboundedMu z := by
          have hA4 : A ^ 4 < z⁻¹ := (lt_inv_comm₀ hzs.1 (pow_pos hA_pos 4)).mp hzs.2
          have hrpow : A < (z⁻¹) ^ (1 / 4 : ℝ) := by
            calc
              A = (A ^ 4) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hA_pos.le]; norm_num
              _ < (z⁻¹) ^ (1 / 4 : ℝ) :=
                Real.rpow_lt_rpow (pow_nonneg hA_pos.le 4) hA4 (by norm_num)
          rw [Real.inv_rpow hzs.1.le, ← Real.rpow_neg hzs.1.le] at hrpow
          rw [schrodingerUnboundedMu]; linarith
        exact mul_le_mul_of_nonneg_right hmu_gt hsqrt_inv_nn
      · simp [g, Set.indicator_of_notMem hzs]
    have hg_norm : eLpNorm g 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) = ENNReal.ofReal (C + 1) := by
      rw [eLpNorm_indicator_const hs_meas.nullMeasurableSet (by norm_num) (by norm_num),
        ← ofReal_norm]
      have hsqrt_inv_nn : 0 ≤ (Real.sqrt δ)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg δ)
      have hrpow_eq :
          ENNReal.ofReal δ ^ (1 / (2 : ℝ≥0∞).toReal) = ENNReal.ofReal (Real.sqrt δ) := by
        rw [ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_pos hδ_pos, Real.sqrt_eq_rpow]
      rw [Real.norm_of_nonneg (mul_nonneg (by linarith) hsqrt_inv_nn), hμs_eq, hrpow_eq,
        ← ENNReal.ofReal_mul (mul_nonneg (by linarith) hsqrt_inv_nn),
        mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hδ_pos).ne', mul_one]
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
      (hg_norm.symm.le.trans hmono)

/-- Smooth ground-state dipolar moment $\mu(z) = \sqrt{2}\sin(\pi z)$ on $(0, 1)$, belonging to
$C^\infty([0, 1]) \cap H^3_{(0)}(0, 1)$ with $\|\mu\|_{L^2(0, 1)} = 1$. -/
noncomputable def schrodingerGroundMu (z : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (Real.pi * z)

theorem schrodingerGroundMu_eq_beamEigFun : schrodingerGroundMu = beamEigFun 1 0 := by
  ext z; simp [schrodingerGroundMu]

theorem contDiff_schrodingerGroundMu : ContDiff ℝ ⊤ schrodingerGroundMu := by
  unfold schrodingerGroundMu; fun_prop

theorem schrodingerGroundMu_boundary :
    schrodingerGroundMu 0 = 0 ∧ schrodingerGroundMu 1 = 0 ∧
      deriv^[2] schrodingerGroundMu 0 = 0 ∧ deriv^[2] schrodingerGroundMu 1 = 0 := by
  rw [schrodingerGroundMu_eq_beamEigFun]; exact beamEigFun_boundary 1 0

theorem abs_schrodingerGroundMu_le_sqrt_two (z : ℝ) :
    |schrodingerGroundMu z| ≤ Real.sqrt 2 := by
  rw [schrodingerGroundMu, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg 2) (Real.abs_sin_le_one _)

theorem memLp_schrodingerGroundMu_real :
    MemLp schrodingerGroundMu 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [schrodingerGroundMu_eq_beamEigFun]; exact memLp_beamEigFun 0

theorem memLp_schrodingerGroundMu_complex :
    MemLp (fun z ↦ (schrodingerGroundMu z : ℂ)) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  memLp_schrodingerGroundMu_real.ofReal

/-- First eigenfunction $\phi_1(z) = \sqrt{2}\sin(\pi z)$ viewed in
$H = L^2((0, 1); \mathbb{C})$. -/
noncomputable def schrodingerGroundState : SchrodingerH :=
  memLp_schrodingerGroundMu_complex.toLp (fun z ↦ (schrodingerGroundMu z : ℂ))

private lemma aestronglyMeasurable_schrodingerGroundMul (φ : SchrodingerH) :
    AEStronglyMeasurable (fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (φ : ℝ → ℂ) z)
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (Continuous.aestronglyMeasurable
    (by unfold schrodingerGroundMu; fun_prop)).mul (Lp.aestronglyMeasurable φ)

/-- Square-integrability of $z \mapsto i\,\mu(z)\,\phi(z)$ on $(0, 1)$ for any $\phi \in H$. -/
theorem memLp_schrodingerGroundMul (φ : SchrodingerH) :
    MemLp (fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (φ : ℝ → ℂ) z) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine ((Lp.memLp φ).norm.const_mul (Real.sqrt 2)).mono'
    (aestronglyMeasurable_schrodingerGroundMul φ) (ae_of_all _ fun z ↦ ?_)
  simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_schrodingerGroundMu_le_sqrt_two z) (norm_nonneg _)

/-- $L^2$-norm bound $\|i\,\mu\,\phi\|_H \le \sqrt{2}\|\phi\|_H$ for
$\mu(z) = \sqrt{2}\sin(\pi z)$. -/
theorem norm_toLp_schrodingerGroundMul_le (φ : SchrodingerH) :
    ‖(memLp_schrodingerGroundMul φ).toLp
        (fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (φ : ℝ → ℂ) z)‖ ≤
      Real.sqrt 2 * ‖φ‖ := by
  rw [Lp.norm_toLp]
  have hle : eLpNorm (fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (φ : ℝ → ℂ) z) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) ≤
      ENNReal.ofReal (Real.sqrt 2) * eLpNorm (φ : ℝ → ℂ) 2
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    calc
      eLpNorm (fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (φ : ℝ → ℂ) z) 2
          (volume.restrict (Set.Ioo (0 : ℝ) 1))
          ≤ eLpNorm (fun z ↦ Real.sqrt 2 * ‖(φ : ℝ → ℂ) z‖) 2
              (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
            refine eLpNorm_mono_ae (aestronglyMeasurable_schrodingerGroundMul φ)
              (ae_of_all _ fun z ↦ ?_)
            simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Real.sqrt_nonneg 2), abs_of_nonneg (norm_nonneg ((φ : ℝ → ℂ) z))]
            exact mul_le_mul_of_nonneg_right (abs_schrodingerGroundMu_le_sqrt_two z)
              (norm_nonneg ((φ : ℝ → ℂ) z))
      _ = ENNReal.ofReal (Real.sqrt 2) * eLpNorm (φ : ℝ → ℂ) 2
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
          change eLpNorm ((Real.sqrt 2 : ℝ) • fun z ↦ ‖(φ : ℝ → ℂ) z‖) 2
            (volume.restrict (Set.Ioo (0 : ℝ) 1)) = _
          rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
            eLpNorm_norm]
          exact Lp.aestronglyMeasurable φ
  calc
    (eLpNorm (fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (φ : ℝ → ℂ) z) 2
        (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal
        ≤ (ENNReal.ofReal (Real.sqrt 2) * eLpNorm (φ : ℝ → ℂ) 2
            (volume.restrict (Set.Ioo (0 : ℝ) 1))).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top φ)) hle
    _ = Real.sqrt 2 * ‖φ‖ := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg 2), Lp.norm_def]

/-- Bounded multiplication operator $(B\phi)(z) = i\,\mu(z)\,\phi(z)$ on
$H = L^2((0, 1); \mathbb{C})$ for $\mu(z) = \sqrt{2}\sin(\pi z)$. -/
noncomputable def schrodingerGroundMulOp : SchrodingerH →L[ℂ] SchrodingerH :=
  LinearMap.mkContinuous
    ({ toFun := fun φ ↦ (memLp_schrodingerGroundMul φ).toLp
         (fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (φ : ℝ → ℂ) z)
       map_add' := fun φ ψ ↦ by
         apply Lp.ext_iff.mpr
         let fφ := (memLp_schrodingerGroundMul φ).toLp
           (fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (φ : ℝ → ℂ) z)
         let fψ := (memLp_schrodingerGroundMul ψ).toLp
           (fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (ψ : ℝ → ℂ) z)
         filter_upwards [(memLp_schrodingerGroundMul (φ + ψ)).coeFn_toLp,
           (memLp_schrodingerGroundMul φ).coeFn_toLp, (memLp_schrodingerGroundMul ψ).coeFn_toLp,
           Lp.coeFn_add φ ψ, Lp.coeFn_add fφ fψ] with z h1 h2 h3 hadd hrhs
         have hsub : ((φ + ψ : SchrodingerH) : ℝ → ℂ) z = (φ : ℝ → ℂ) z + (ψ : ℝ → ℂ) z := hadd
         have hrhs' : ((fφ + fψ : SchrodingerH) : ℝ → ℂ) z =
             (fφ : ℝ → ℂ) z + (fψ : ℝ → ℂ) z := hrhs
         rw [h1, hrhs', h2, h3, hsub]
         ring
       map_smul' := fun c φ ↦ by
         apply Lp.ext_iff.mpr
         let fφ := (memLp_schrodingerGroundMul φ).toLp
           (fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (φ : ℝ → ℂ) z)
         filter_upwards [(memLp_schrodingerGroundMul (c • φ)).coeFn_toLp,
           (memLp_schrodingerGroundMul φ).coeFn_toLp, Lp.coeFn_smul c φ,
           Lp.coeFn_smul c fφ] with z h1 h2 hsmul hrhs
         have hsub : ((c • φ : SchrodingerH) : ℝ → ℂ) z = c * (φ : ℝ → ℂ) z := hsmul
         have hrhs' : ((c • fφ : SchrodingerH) : ℝ → ℂ) z = c * (fφ : ℝ → ℂ) z := hrhs
         rw [RingHom.id_apply, h1, hrhs', h2, hsub]
         ring } : SchrodingerH →ₗ[ℂ] SchrodingerH)
    (Real.sqrt 2) norm_toLp_schrodingerGroundMul_le

theorem schrodingerGroundMulOp_coeFn (φ : SchrodingerH) :
    (schrodingerGroundMulOp φ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun z ↦ Complex.I * (schrodingerGroundMu z : ℂ) * (φ : ℝ → ℂ) z :=
  (memLp_schrodingerGroundMul φ).coeFn_toLp

theorem norm_schrodingerGroundMulOp_le : ‖schrodingerGroundMulOp‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg 2) norm_toLp_schrodingerGroundMul_le

/-- $\|\mu\|_{L^2(0, 1)} = 1$ for $\mu(z) = \sqrt{2}\sin(\pi z)$. -/
theorem norm_schrodingerGroundMu_L2 :
    ‖memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu‖ = 1 := by
  have hsq : ‖memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun z ↦ inner ℝ
        ((memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu : ℝ → ℝ) z)
        ((memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu : ℝ → ℝ) z)) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun z ↦ beamEigFun 1 0 z * beamEigFun 1 0 z := by
      filter_upwards [memLp_schrodingerGroundMu_real.coeFn_toLp] with z hz
      rw [hz, schrodingerGroundMu_eq_beamEigFun]; rfl
    rw [integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_beamEigFun_mul_eq_ite zero_lt_one 0 0]
    simp
  nlinarith [norm_nonneg (memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu)]

/-- $\|\phi_1\|_H = 1$ for $\phi_1(z) = \sqrt{2}\sin(\pi z)$ in $H = L^2((0, 1); \mathbb{C})$. -/
theorem norm_schrodingerGroundState : ‖schrodingerGroundState‖ = 1 := by
  have hsq : ‖schrodingerGroundState‖ ^ 2 = 1 := by
    have hre : (inner ℂ schrodingerGroundState schrodingerGroundState).re =
        ‖schrodingerGroundState‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← hre, L2.inner_def]
    change Complex.reCLM (∫ z, inner ℂ ((schrodingerGroundState : ℝ → ℂ) z)
      ((schrodingerGroundState : ℝ → ℂ) z) ∂volume.restrict (Set.Ioo (0 : ℝ) 1)) = 1
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    have hae : (fun z ↦ Complex.reCLM (inner ℂ ((schrodingerGroundState : ℝ → ℂ) z)
        ((schrodingerGroundState : ℝ → ℂ) z))) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun z ↦ beamEigFun 1 0 z * beamEigFun 1 0 z := by
      filter_upwards [memLp_schrodingerGroundMu_complex.coeFn_toLp] with z hz
      dsimp only [schrodingerGroundState]; rw [hz]
      simp only [Complex.reCLM_apply, RCLike.inner_apply, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Complex.ofReal_re, schrodingerGroundMu_eq_beamEigFun]
    rw [integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_beamEigFun_mul_eq_ite zero_lt_one 0 0]
    simp
  nlinarith [norm_nonneg schrodingerGroundState]

private lemma integral_four_sin_pow_four :
    ∫ z in (0 : ℝ)..1, 4 * Real.sin (Real.pi * z) ^ 4 = 3 / 2 := by
  have hpt : (fun z : ℝ ↦ 4 * Real.sin (Real.pi * z) ^ 4) =
      fun z ↦ ((3 / 2 : ℝ) - 2 * Real.cos ((2 * Real.pi) * z)) +
        (1 / 2 : ℝ) * Real.cos ((4 * Real.pi) * z) := by
    ext z
    have h1 : Real.cos ((2 * Real.pi) * z) = 1 - 2 * Real.sin (Real.pi * z) ^ 2 := by
      rw [show (2 * Real.pi) * z = 2 * (Real.pi * z) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * z)]
    have h2 : Real.cos ((4 * Real.pi) * z) = 2 * Real.cos ((2 * Real.pi) * z) ^ 2 - 1 := by
      rw [show (4 * Real.pi) * z = 2 * ((2 * Real.pi) * z) by ring, Real.cos_two_mul]
    rw [h2, h1]; ring
  have hc1 : Continuous (fun _ : ℝ ↦ (3 / 2 : ℝ)) := continuous_const
  have hc2 : Continuous (fun z : ℝ ↦ 2 * Real.cos ((2 * Real.pi) * z)) := by fun_prop
  have hc3 : Continuous (fun z : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((4 * Real.pi) * z)) := by fun_prop
  have hint2 := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t)
    (c := 2 * Real.pi) (mul_ne_zero two_ne_zero Real.pi_ne_zero) (a := 0) (b := 1)
  have hint4 := intervalIntegral.integral_comp_mul_left (fun t ↦ Real.cos t)
    (c := 4 * Real.pi) (mul_ne_zero (by norm_num) Real.pi_ne_zero) (a := 0) (b := 1)
  rw [integral_cos, smul_eq_mul] at hint2 hint4
  rw [hpt, intervalIntegral.integral_add
      (f := fun z ↦ (3 / 2 : ℝ) - 2 * Real.cos ((2 * Real.pi) * z))
      (g := fun z ↦ (1 / 2 : ℝ) * Real.cos ((4 * Real.pi) * z))
      ((hc1.sub hc2).intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1),
    intervalIntegral.integral_sub (f := fun _ ↦ (3 / 2 : ℝ))
      (g := fun z ↦ 2 * Real.cos ((2 * Real.pi) * z))
      (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hint2, hint4, intervalIntegral.integral_const]
  simp only [mul_zero, mul_one, Real.sin_zero, sub_zero, smul_eq_mul,
    show 2 * Real.pi = (2 : ℕ) * Real.pi by norm_num,
    show 4 * Real.pi = (4 : ℕ) * Real.pi by norm_num, Real.sin_nat_mul_pi]
  norm_num

/-- Exact norm $\|B\phi_1\|_H = \sqrt{3/2}$ on the ground state
$\phi_1(z) = \sqrt{2}\sin(\pi z)$. -/
theorem norm_schrodingerGroundMulOp_groundState :
    ‖schrodingerGroundMulOp schrodingerGroundState‖ = Real.sqrt (3 / 2) := by
  have hsq : ‖schrodingerGroundMulOp schrodingerGroundState‖ ^ 2 = 3 / 2 := by
    have hre : (inner ℂ (schrodingerGroundMulOp schrodingerGroundState)
        (schrodingerGroundMulOp schrodingerGroundState)).re =
        ‖schrodingerGroundMulOp schrodingerGroundState‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [← hre, L2.inner_def]
    change Complex.reCLM
      (∫ z, inner ℂ ((schrodingerGroundMulOp schrodingerGroundState : ℝ → ℂ) z)
        ((schrodingerGroundMulOp schrodingerGroundState : ℝ → ℂ) z)
        ∂volume.restrict (Set.Ioo (0 : ℝ) 1)) = 3 / 2
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner _ _)]
    have hae : (fun z ↦ Complex.reCLM
        (inner ℂ ((schrodingerGroundMulOp schrodingerGroundState : ℝ → ℂ) z)
          ((schrodingerGroundMulOp schrodingerGroundState : ℝ → ℂ) z))) =ᵐ[
        volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun z ↦ 4 * Real.sin (Real.pi * z) ^ 4 := by
      filter_upwards [schrodingerGroundMulOp_coeFn schrodingerGroundState,
        memLp_schrodingerGroundMu_complex.coeFn_toLp] with z hB hφ
      rw [Complex.reCLM_apply, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re, hB]
      dsimp only [schrodingerGroundState]; rw [hφ]
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        schrodingerGroundMu, abs_of_nonneg (Real.sqrt_nonneg 2)]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      calc
        (Real.sqrt 2 * |Real.sin (Real.pi * z)| * (Real.sqrt 2 * |Real.sin (Real.pi * z)|)) ^ 2
            = (Real.sqrt 2 ^ 2) ^ 2 * (|Real.sin (Real.pi * z)| ^ 2) ^ 2 := by ring
        _ = 4 * Real.sin (Real.pi * z) ^ 4 := by rw [h2, sq_abs]; ring
    rw [integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_four_sin_pow_four]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- **Counterexample to $\|B\| = \|\mu\|_{L^2(0, 1)}$ (Section 6, line 646)**: for the smooth
ground-state dipolar moment $\mu(z) = \sqrt{2}\sin(\pi z)$, we have $\|\mu\|_{L^2(0, 1)} = 1$
whereas $\|B\| \ge \|B\phi_1\|_H = \sqrt{3/2} > 1$. -/
theorem schrodinger_opNorm_gt_L2Norm :
    ‖memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu‖ = 1 ∧
      1 < ‖schrodingerGroundMulOp‖ := by
  refine ⟨norm_schrodingerGroundMu_L2, ?_⟩
  have hlt : (1 : ℝ) < Real.sqrt (3 / 2) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hle : Real.sqrt (3 / 2) ≤ ‖schrodingerGroundMulOp‖ := by
    calc
      Real.sqrt (3 / 2) = ‖schrodingerGroundMulOp schrodingerGroundState‖ :=
        norm_schrodingerGroundMulOp_groundState.symm
      _ ≤ ‖schrodingerGroundMulOp‖ * ‖schrodingerGroundState‖ :=
        schrodingerGroundMulOp.le_opNorm _
      _ = ‖schrodingerGroundMulOp‖ := by rw [norm_schrodingerGroundState, mul_one]
  exact lt_of_lt_of_le hlt hle

/-! ### 3. Counterexample to Corollary 2 (`dn_schrodinger`) with $\|\mu\|_{L^2(0, 1)}$ -/

/-- Normalized Dirichlet Laplacian eigenfunction $e_{n+1}(z) = \sqrt{2}\sin((n+1)\pi z)$ in
$\mathbb{C}$. -/
noncomputable def errataSchrodingerEigFun (n : ℕ) (z : ℝ) : ℂ := (beamEigFun 1 n z : ℂ)

/-- Square-integrability of $e_{n+1}$ on $(0, 1)$. -/
lemma memLp_errataSchrodingerEigFun (n : ℕ) :
    MemLp (errataSchrodingerEigFun n) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  (memLp_beamEigFun n).ofReal

/-- Normalized Dirichlet Laplacian eigenfunction $e_{n+1}$ in $H = L^2((0, 1); \mathbb{C})$. -/
noncomputable def errataSchrodingerEigFunLp (n : ℕ) : SchrodingerH :=
  (memLp_errataSchrodingerEigFun n).toLp (errataSchrodingerEigFun n)

private lemma errataSchrodingerEigFunLp_zero_eq :
    errataSchrodingerEigFunLp 0 = schrodingerGroundState := by
  apply Lp.ext_iff.mpr
  filter_upwards [(memLp_errataSchrodingerEigFun 0).coeFn_toLp,
    memLp_schrodingerGroundMu_complex.coeFn_toLp] with z h1 h2
  dsimp only [errataSchrodingerEigFunLp, schrodingerGroundState]
  rw [h1, h2, errataSchrodingerEigFun, schrodingerGroundMu_eq_beamEigFun]

/-- Orthonormality of $\{e_{n+1}\}_{n \in \mathbb{N}}$ in $H = L^2((0, 1); \mathbb{C})$. -/
lemma orthonormal_errataSchrodingerEigFunLp : Orthonormal ℂ errataSchrodingerEigFunLp := by
  rw [orthonormal_iff_ite]; intro m n; rw [L2.inner_def]
  have hae : (fun z ↦ inner ℂ ((errataSchrodingerEigFunLp m : ℝ → ℂ) z)
      ((errataSchrodingerEigFunLp n : ℝ → ℂ) z)) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun z ↦ RCLike.ofReal (beamEigFun 1 m z * beamEigFun 1 n z) := by
    filter_upwards [(memLp_errataSchrodingerEigFun m).coeFn_toLp,
      (memLp_errataSchrodingerEigFun n).coeFn_toLp] with z hm hn
    simp only [errataSchrodingerEigFunLp, hm, hn, errataSchrodingerEigFun, RCLike.inner_apply,
      Complex.conj_ofReal]
    change ((beamEigFun 1 n z : ℝ) : ℂ) * ((beamEigFun 1 m z : ℝ) : ℂ) =
      ((beamEigFun 1 m z * beamEigFun 1 n z : ℝ) : ℂ)
    rw [← Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae hae, integral_ofReal, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_beamEigFun_mul_eq_ite zero_lt_one m n]
  split_ifs <;> simp

/-- Completeness of $\{e_{n+1}\}_{n \in \mathbb{N}}$ in $H = L^2((0, 1); \mathbb{C})$. -/
lemma orthogonal_span_errataSchrodingerEigFunLp_eq_bot :
    (Submodule.span ℂ (Set.range errataSchrodingerEigFunLp))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro g hg; rw [Submodule.mem_orthogonal] at hg
  have horth_part : ∀ (part : ℂ →L[ℝ] ℝ) (k : ℕ), 0 < k →
      ∫ z in (0 : ℝ)..1, part ((g : ℝ → ℂ) z) *
        Real.sin ((k : ℝ) * Real.pi * (z - 0) / (1 - 0)) = 0 := by
    intro part k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hinner : inner ℂ (errataSchrodingerEigFunLp n) g = 0 :=
      hg (errataSchrodingerEigFunLp n) (Submodule.subset_span ⟨n, rfl⟩)
    rw [L2.inner_def] at hinner
    have hp := congrArg part hinner
    rw [map_zero, ← part.integral_comp_comm (L2.integrable_inner _ _)] at hp
    have hae : (fun z ↦ part (inner ℂ ((errataSchrodingerEigFunLp n : ℝ → ℂ) z)
        ((g : ℝ → ℂ) z))) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun z ↦ Real.sqrt 2 * (part ((g : ℝ → ℂ) z) *
          Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * (z - 0) / (1 - 0))) := by
      filter_upwards [(memLp_errataSchrodingerEigFun n).coeFn_toLp] with z hn
      simp only [errataSchrodingerEigFunLp, hn, errataSchrodingerEigFun, RCLike.inner_apply,
        Complex.conj_ofReal, beamEigFun_apply, sub_zero, div_one]
      have hmul : (g : ℝ → ℂ) z * ((Real.sqrt 2 *
          Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * z) : ℝ) : ℂ) =
          (Real.sqrt 2 * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * z)) • (g : ℝ → ℂ) z := by
        rw [Complex.real_smul, show Real.pi * ((n + 1 : ℕ) : ℝ) * z =
          ((n + 1 : ℕ) : ℝ) * Real.pi * z by ring]
        push_cast; ring
      rw [hmul, part.map_smul, smul_eq_mul]; ring
    rw [integral_congr_ae hae, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const_mul,
      mul_eq_zero] at hp
    exact hp.resolve_left (Real.sqrt_pos.mpr zero_lt_two).ne'
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
  have hre_zero : (fun z ↦ ((g : ℝ → ℂ) z).re) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
    have hmem : MemLp (fun z ↦ Complex.reCLM ((g : ℝ → ℂ) z)) 2
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Complex.reCLM.comp_memLp g
    have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
      (hmem.integrable one_le_two) (horth_part Complex.reCLM)
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
  have him_zero : (fun z ↦ ((g : ℝ → ℂ) z).im) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] 0 := by
    have hmem : MemLp (fun z ↦ Complex.imCLM ((g : ℝ → ℂ) z)) 2
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]; exact Complex.imCLM.comp_memLp g
    have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero
      (hmem.integrable one_le_two) (horth_part Complex.imCLM)
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
  apply Lp.ext_iff.mpr
  filter_upwards [hre_zero, him_zero, Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))]
    with z hre him hzero
  rw [hzero]; apply Complex.ext <;> simpa using ‹_›

/-- Orthonormal Hilbert basis $\{e_{n+1}\}_{n \in \mathbb{N}}$ of $H = L^2((0, 1); \mathbb{C})$. -/
noncomputable def errataSchrodingerHilbertBasis : HilbertBasis ℕ ℂ SchrodingerH :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_errataSchrodingerEigFunLp
    orthogonal_span_errataSchrodingerEigFunLp_eq_bot

/-- Dirichlet eigenvalue $\lambda_{n+1} = ((n+1)\pi)^2$ of $-\partial_z^2$ on $(0, 1)$. -/
noncomputable def errataSchrodingerEigVal (n : ℕ) : ℝ :=
  (Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2

/-- Spectral unitary phase factor $e^{-i((n+1)\pi)^2 t}$ for the $n$-th mode. -/
noncomputable def errataSchrodingerPhase (t : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (-Complex.I * ((errataSchrodingerEigVal n * t : ℝ) : ℂ))

private lemma norm_errataSchrodingerPhase (t : ℝ) (n : ℕ) : ‖errataSchrodingerPhase t n‖ = 1 := by
  have heq : -Complex.I * ((errataSchrodingerEigVal n * t : ℝ) : ℂ) =
      ((-(errataSchrodingerEigVal n * t) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [errataSchrodingerPhase, heq, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  let f' : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I) * Complex.I
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ), HasDerivWithinAt f (f' t) Set.univ t := fun t _ ↦
    ((((Complex.ofRealCLM.hasDerivAt).mul_const Complex.I).cexp).congr_deriv
      (by simp [f'])).hasDerivWithinAt
  have hbound : ∀ t ∈ (Set.univ : Set ℝ), ‖f' t‖ ≤ (1 : ℝ) := fun t _ ↦ by
    simp [f', Complex.norm_exp_ofReal_mul_I]
  simpa [f] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound convex_univ
    trivial trivial (x := (0 : ℝ)) (y := θ)

private lemma errataSchrodingerPhase_zero (n : ℕ) : errataSchrodingerPhase 0 n = 1 := by
  simp [errataSchrodingerPhase]

private lemma errataSchrodingerPhase_add (s t : ℝ) (n : ℕ) :
    errataSchrodingerPhase (s + t) n = errataSchrodingerPhase s n * errataSchrodingerPhase t n := by
  rw [errataSchrodingerPhase, errataSchrodingerPhase, errataSchrodingerPhase, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- Preservation of $\ell^2$ membership under spectral phase multiplication. -/
lemma memℓp_phase_mul (t : ℝ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n ↦ errataSchrodingerPhase t n * x n) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  exact ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp x)).congr
    fun n ↦ by simp [norm_errataSchrodingerPhase]

/-- Diagonal unitary evolution on $\ell^2(\mathbb{N}; \mathbb{C})$ at time $t \in \mathbb{R}$. -/
noncomputable def lpSchrodingerPhase (t : ℝ) :
    lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun n ↦ errataSchrodingerPhase t n * x n, memℓp_phase_mul t x⟩
  invFun x := ⟨fun n ↦ errataSchrodingerPhase (-t) n * x n, memℓp_phase_mul (-t) x⟩
  left_inv x := by
    ext n; change errataSchrodingerPhase (-t) n * (errataSchrodingerPhase t n * x n) = x n
    rw [← mul_assoc, ← errataSchrodingerPhase_add, neg_add_cancel,
      errataSchrodingerPhase_zero, one_mul]
  right_inv x := by
    ext n; change errataSchrodingerPhase t n * (errataSchrodingerPhase (-t) n * x n) = x n
    rw [← mul_assoc, ← errataSchrodingerPhase_add, add_neg_cancel,
      errataSchrodingerPhase_zero, one_mul]
  map_add' x y := by
    ext n; change errataSchrodingerPhase t n * (x n + y n) =
      errataSchrodingerPhase t n * x n + errataSchrodingerPhase t n * y n; ring
  map_smul' c x := by
    ext n
    change errataSchrodingerPhase t n * (c * x n) = c * (errataSchrodingerPhase t n * x n)
    ring
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
    congr 1; refine tsum_congr fun n ↦ ?_
    change ‖errataSchrodingerPhase t n * x n‖ ^ (2 : ℝ) = ‖x n‖ ^ (2 : ℝ)
    simp [norm_errataSchrodingerPhase]

/-- Unitary group $\{e^{tA}\}_{t \in \mathbb{R}}$ on $H = L^2((0, 1); \mathbb{C})$. -/
noncomputable def errataSchrodingerUnitary (t : ℝ) : SchrodingerH ≃ₗᵢ[ℂ] SchrodingerH :=
  (errataSchrodingerHilbertBasis.repr.trans (lpSchrodingerPhase t)).trans
    errataSchrodingerHilbertBasis.repr.symm

/-- Identity property $e^{0A} = I$ of the Schrödinger unitary group. -/
lemma errataSchrodingerUnitary_zero_apply (x : SchrodingerH) :
    errataSchrodingerUnitary 0 x = x := by
  apply errataSchrodingerHilbertBasis.repr.injective; ext n
  simp [errataSchrodingerUnitary, lpSchrodingerPhase, errataSchrodingerPhase_zero]

/-- Group law $e^{(s+t)A} = e^{sA} e^{tA}$ of the Schrödinger unitary group. -/
lemma errataSchrodingerUnitary_add_apply (s t : ℝ) (x : SchrodingerH) :
    errataSchrodingerUnitary (s + t) x =
      errataSchrodingerUnitary s (errataSchrodingerUnitary t x) := by
  apply errataSchrodingerHilbertBasis.repr.injective; ext n
  simp [errataSchrodingerUnitary, lpSchrodingerPhase, errataSchrodingerPhase_add, mul_assoc]

private lemma errataSchrodingerUnitary_groundState (t : ℝ) :
    errataSchrodingerUnitary t schrodingerGroundState =
      errataSchrodingerPhase t 0 • schrodingerGroundState := by
  have hb0 : errataSchrodingerHilbertBasis 0 = schrodingerGroundState := by
    rw [errataSchrodingerHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot,
      errataSchrodingerEigFunLp_zero_eq]
  rw [← hb0]; apply errataSchrodingerHilbertBasis.repr.injective; ext n
  simp only [errataSchrodingerUnitary, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul]
  change errataSchrodingerPhase t n * ((lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) n) =
    errataSchrodingerPhase t 0 * ((lp.single 2 0 (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2) n)
  by_cases hn : n = 0
  · subst hn; rfl
  · simp [lp.single_apply, hn]

/-- Strong continuity of $t \mapsto e^{tA} x$ for every $x \in H$. -/
lemma continuous_errataSchrodingerUnitary_apply (x : SchrodingerH) :
    Continuous fun t : ℝ ↦ errataSchrodingerUnitary t x := by
  rw [Metric.continuous_iff]; intro t₀ ε hε
  let y : lp (fun _ : ℕ ↦ ℂ) 2 := errataSchrodingerHilbertBasis.repr x
  have hsum : Summable fun n : ℕ ↦ ‖y n‖ ^ (2 : ℝ) :=
    (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp y)
  have hcont_fin : ∀ M : ℕ, Continuous fun t : ℝ ↦
      ∑ n ∈ Finset.range M,
        ‖(errataSchrodingerPhase t n - errataSchrodingerPhase t₀ n) * y n‖ ^ (2 : ℝ) := by
    intro M; induction M with
    | zero => simp [continuous_const]
    | succ M ih =>
      simp only [Finset.sum_range_succ]
      have hp : Continuous fun t : ℝ ↦ errataSchrodingerPhase t M := by
        unfold errataSchrodingerPhase; fun_prop
      exact ih.add
        (((hp.sub continuous_const).mul continuous_const).norm.rpow_const (by norm_num))
  have htail_tendsto := (Summable.hasSum_iff_tendsto_nat hsum).mp hsum.hasSum
  have heps : (∑' n : ℕ, ‖y n‖ ^ (2 : ℝ)) - (ε / 4) ^ 2 < ∑' n : ℕ, ‖y n‖ ^ (2 : ℝ) := by
    linarith [sq_pos_of_pos (by linarith : 0 < ε / 4)]
  obtain ⟨N, hN⟩ := ((tendsto_order.mp htail_tendsto).1 _ heps).exists
  have hfin_zero : (∑ n ∈ Finset.range N,
      ‖(errataSchrodingerPhase t₀ n - errataSchrodingerPhase t₀ n) * y n‖ ^ (2 : ℝ)) = 0 := by simp
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hcont_fin N).continuousAt ((ε / 2) ^ 2)
    (sq_pos_of_pos (by linarith))
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  rw [dist_eq_norm, ← errataSchrodingerHilbertBasis.repr.norm_map]
  have hsq_lt : ‖lpSchrodingerPhase t y - lpSchrodingerPhase t₀ y‖ ^ 2 < ε ^ 2 := by
    have hnorm_sq : ‖lpSchrodingerPhase t y - lpSchrodingerPhase t₀ y‖ ^ 2 =
        ∑' n : ℕ, ‖(errataSchrodingerPhase t n - errataSchrodingerPhase t₀ n) * y n‖ ^ (2 : ℝ) := by
      rw [lp.norm_eq_tsum_rpow (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      norm_num; refine tsum_congr fun n ↦ ?_
      have hc1 : ((lpSchrodingerPhase t y : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) n =
          errataSchrodingerPhase t n * y n := rfl
      have hc2 : ((lpSchrodingerPhase t₀ y : lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) n =
          errataSchrodingerPhase t₀ n * y n := rfl
      rw [hc1, hc2, ← sub_mul, norm_mul]
    have hterm_le : ∀ n : ℕ,
        ‖(errataSchrodingerPhase t n - errataSchrodingerPhase t₀ n) * y n‖ ^ (2 : ℝ) ≤
        4 * ‖y n‖ ^ (2 : ℝ) := by
      intro n
      have hbnd :
          ‖(errataSchrodingerPhase t n - errataSchrodingerPhase t₀ n) * y n‖ ≤ 2 * ‖y n‖ := by
        rw [norm_mul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc
          ‖errataSchrodingerPhase t n - errataSchrodingerPhase t₀ n‖
              ≤ ‖errataSchrodingerPhase t n‖ + ‖errataSchrodingerPhase t₀ n‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_errataSchrodingerPhase, norm_errataSchrodingerPhase]; norm_num
      calc
        ‖(errataSchrodingerPhase t n - errataSchrodingerPhase t₀ n) * y n‖ ^ (2 : ℝ)
            ≤ (2 * ‖y n‖) ^ (2 : ℝ) := Real.rpow_le_rpow (norm_nonneg _) hbnd (by norm_num)
        _ = 4 * ‖y n‖ ^ (2 : ℝ) := by rw [Real.mul_rpow zero_le_two (norm_nonneg _)]; norm_num
    have hsum_diff : Summable fun n : ℕ ↦
        ‖(errataSchrodingerPhase t n - errataSchrodingerPhase t₀ n) * y n‖ ^ (2 : ℝ) :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hterm_le
        (hsum.mul_left 4)
    rw [hnorm_sq, ← hsum_diff.sum_add_tsum_nat_add N]
    have hfin_lt : (∑ n ∈ Finset.range N,
        ‖(errataSchrodingerPhase t n - errataSchrodingerPhase t₀ n) * y n‖ ^ (2 : ℝ)) <
          (ε / 2) ^ 2 := by
      have h := hδ ht
      rw [Real.dist_eq, hfin_zero, sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at h
      exact h
    have htail_y : (∑' n : ℕ, ‖y (n + N)‖ ^ (2 : ℝ)) ≤ (ε / 4) ^ 2 := by
      rw [← hsum.sum_add_tsum_nat_add N] at hN; linarith
    have htail_le : (∑' n : ℕ,
        ‖(errataSchrodingerPhase t (n + N) - errataSchrodingerPhase t₀ (n + N)) *
        y (n + N)‖ ^ (2 : ℝ)) ≤ (ε / 2) ^ 2 := by
      calc
        (∑' n : ℕ, ‖(errataSchrodingerPhase t (n + N) - errataSchrodingerPhase t₀ (n + N)) *
            y (n + N)‖ ^ (2 : ℝ))
            ≤ ∑' n : ℕ, 4 * ‖y (n + N)‖ ^ (2 : ℝ) :=
              (hsum_diff.comp_injective (add_left_injective N)).tsum_le_tsum
                (fun n ↦ hterm_le (n + N)) ((hsum.comp_injective (add_left_injective N)).mul_left 4)
        _ = 4 * ∑' n : ℕ, ‖y (n + N)‖ ^ (2 : ℝ) := tsum_mul_left
        _ ≤ 4 * (ε / 4) ^ 2 := mul_le_mul_of_nonneg_left htail_y zero_le_four
        _ = (ε / 2) ^ 2 := by ring
    nlinarith [sq_pos_of_pos hε]
  simpa [errataSchrodingerUnitary, y] using
    (by nlinarith [norm_nonneg (lpSchrodingerPhase t y - lpSchrodingerPhase t₀ y)] :
      ‖lpSchrodingerPhase t y - lpSchrodingerPhase t₀ y‖ < ε)

/-- Contraction semigroup $\{e^{tA}\}_{t \ge 0}$ on $H = L^2((0, 1); \mathbb{C})$. -/
noncomputable def schrodingerContractionSemigroup :
    TauCeti.Semigroups.ContractionSemigroup SchrodingerH where
  toFun t :=
    ((errataSchrodingerUnitary (t : ℝ)).toLinearIsometry.toContinuousLinearMap).restrictScalars ℝ
  map_zero' := by ext x : 1; exact errataSchrodingerUnitary_zero_apply x
  map_add' s t := by ext x : 1; exact errataSchrodingerUnitary_add_apply (s : ℝ) (t : ℝ) x
  continuousAt_zero' x :=
    ((continuous_errataSchrodingerUnitary_apply x).comp continuous_subtype_val).continuousAt
  contracting t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]; exact ((errataSchrodingerUnitary (t : ℝ)).norm_map x).le

/-- Unitary $C_0$-semigroup $\{e^{tA}\}_{t \ge 0}$ on $H = L^2((0, 1); \mathbb{C})$ generated by
$A\phi = i\phi''$ with Dirichlet boundary conditions. -/
noncomputable def schrodingerSemigroup :
    TauCeti.Semigroups.StronglyContinuousSemigroup SchrodingerH :=
  schrodingerContractionSemigroup.toStronglyContinuousSemigroup

private lemma schrodingerSemigroup_realOperator_of_nonneg {t : ℝ} (ht : 0 ≤ t)
    (x : SchrodingerH) : schrodingerSemigroup.realOperator t x = errataSchrodingerUnitary t x := by
  have ht_eq : (⟨t, ht⟩ : ℝ≥0) = t.toNNReal := (Real.toNNReal_of_nonneg ht).symm
  rw [schrodingerSemigroup, TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def,
    ← ht_eq]
  simp [schrodingerContractionSemigroup]; rfl

private lemma schrodingerSemigroup_hasGrowthBound :
    schrodingerSemigroup.HasGrowthBound 0 1 := by
  rw [schrodingerSemigroup]; exact schrodingerContractionSemigroup.hasGrowthBound

private lemma fourier_coeff_groundMul_bound (n : ℕ) :
    ‖errataSchrodingerHilbertBasis.repr (schrodingerGroundMulOp schrodingerGroundState) n‖ ≤
      32 / ((n + 1 : ℕ) : ℝ) ^ 3 := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  have hb_eq : errataSchrodingerHilbertBasis n = errataSchrodingerEigFunLp n := by
    rw [errataSchrodingerHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  have hae : (fun z ↦ inner ℂ ((errataSchrodingerHilbertBasis n : ℝ → ℂ) z)
      ((schrodingerGroundMulOp schrodingerGroundState : ℝ → ℂ) z)) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun z ↦ Complex.I * RCLike.ofReal (2 * Real.sqrt 2 * (Real.sin (Real.pi * z) ^ 2 *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * z))) := by
    filter_upwards [(memLp_errataSchrodingerEigFun n).coeFn_toLp,
      schrodingerGroundMulOp_coeFn schrodingerGroundState,
      memLp_schrodingerGroundMu_complex.coeFn_toLp] with z hbn hB hφ
    rw [hb_eq, hB]
    dsimp only [errataSchrodingerEigFunLp, schrodingerGroundState]
    rw [hbn, hφ, errataSchrodingerEigFun, schrodingerGroundMu, beamEigFun_apply,
      RCLike.inner_apply, Complex.conj_ofReal]
    simp only [div_one]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two]; norm_num
    have harg : Real.pi * ((n + 1 : ℕ) : ℝ) * z = ((n + 1 : ℕ) : ℝ) * Real.pi * z := by ring
    rw [harg]
    change Complex.I * ((Real.sqrt 2 * Real.sin (Real.pi * z) : ℝ) : ℂ) *
        ((Real.sqrt 2 * Real.sin (Real.pi * z) : ℝ) : ℂ) *
        ((Real.sqrt 2 * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * z) : ℝ) : ℂ) =
      Complex.I * ((2 * Real.sqrt 2 * (Real.sin (Real.pi * z) ^ 2 *
        Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * z)) : ℝ) : ℂ)
    calc
      Complex.I * ((Real.sqrt 2 * Real.sin (Real.pi * z) : ℝ) : ℂ) *
          ((Real.sqrt 2 * Real.sin (Real.pi * z) : ℝ) : ℂ) *
          ((Real.sqrt 2 * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * z) : ℝ) : ℂ)
          = Complex.I * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) *
              ((Real.sqrt 2 * (Real.sin (Real.pi * z) ^ 2 *
                Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * z)) : ℝ) : ℂ)) := by
            simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
      _ = Complex.I * ((2 * Real.sqrt 2 * (Real.sin (Real.pi * z) ^ 2 *
            Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * z)) : ℝ) : ℂ) := by
            rw [h2]; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  rw [integral_congr_ae hae, integral_const_mul, integral_ofReal,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, norm_mul, Complex.norm_I, one_mul,
    RCLike.norm_ofReal, intervalIntegral.integral_const_mul, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.sqrt 2)]
  let k : ℝ := ((n + 1 : ℕ) : ℝ)
  have hk_pos : 0 < k := by positivity
  let g : ℝ → ℝ := fun z ↦ Real.sin (Real.pi * z) ^ 2
  let g₁ : ℝ → ℝ := fun z ↦ Real.pi * Real.sin (2 * Real.pi * z)
  let g₂ : ℝ → ℝ := fun z ↦ 2 * Real.pi ^ 2 * Real.cos (2 * Real.pi * z)
  let g₃ : ℝ → ℝ := fun z ↦ -(4 * Real.pi ^ 3 * Real.sin (2 * Real.pi * z))
  have hg₁ : ∀ z, HasDerivAt g (g₁ z) z := fun z ↦ by
    have h := ((Real.hasDerivAt_sin (Real.pi * z)).comp z
      ((hasDerivAt_id z).const_mul Real.pi)).pow 2
    refine h.congr_deriv ?_
    dsimp [g₁]
    rw [show 2 * Real.pi * z = 2 * (Real.pi * z) by ring, Real.sin_two_mul]
    ring
  have hg₂ : ∀ z, HasDerivAt g₁ (g₂ z) z := fun z ↦ by
    have h := ((Real.hasDerivAt_sin (2 * Real.pi * z)).comp z
      ((hasDerivAt_id z).const_mul (2 * Real.pi))).const_mul Real.pi
    refine h.congr_deriv ?_; dsimp [g₂]; ring
  have hg₃ : ∀ z, HasDerivAt g₂ (g₃ z) z := fun z ↦ by
    have h := ((Real.hasDerivAt_cos (2 * Real.pi * z)).comp z
      ((hasDerivAt_id z).const_mul (2 * Real.pi))).const_mul (2 * Real.pi ^ 2)
    refine h.congr_deriv ?_; dsimp [g₃]; ring
  have hs_deriv : ∀ z, HasDerivAt (fun x ↦ -(Real.cos (k * Real.pi * x) / (k * Real.pi)))
      (Real.sin (k * Real.pi * z)) z := fun z ↦ by
    have h := (((Real.hasDerivAt_cos (k * Real.pi * z)).comp z
      ((hasDerivAt_id z).const_mul (k * Real.pi))).div_const (k * Real.pi)).neg
    refine h.congr_deriv ?_; field_simp [hk_pos.ne', Real.pi_ne_zero]
  have hc_deriv : ∀ z, HasDerivAt (fun x ↦ Real.sin (k * Real.pi * x) / (k * Real.pi))
      (Real.cos (k * Real.pi * z)) z := fun z ↦ by
    have h := ((Real.hasDerivAt_sin (k * Real.pi * z)).comp z
      ((hasDerivAt_id z).const_mul (k * Real.pi))).div_const (k * Real.pi)
    refine h.congr_deriv ?_; field_simp [hk_pos.ne', Real.pi_ne_zero]
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun z _ ↦ hg₁ z) (fun z _ ↦ hs_deriv z)
    ((by fun_prop : Continuous g₁).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun z ↦ Real.sin (k * Real.pi * z)).intervalIntegrable 0 1)
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun z _ ↦ hg₂ z) (fun z _ ↦ hc_deriv z)
    ((by fun_prop : Continuous g₂).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun z ↦ Real.cos (k * Real.pi * z)).intervalIntegrable 0 1)
  have hibp3 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (fun z _ ↦ hg₃ z) (fun z _ ↦ hs_deriv z)
    ((by fun_prop : Continuous g₃).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun z ↦ Real.sin (k * Real.pi * z)).intervalIntegrable 0 1)
  have hsin1 : Real.sin (k * Real.pi * 1) = 0 := by
    rw [mul_one]; exact Real.sin_nat_mul_pi (n + 1)
  have hint_eq : ∫ z in (0 : ℝ)..1, g z * Real.sin (k * Real.pi * z) =
      -(1 / (k * Real.pi) ^ 2) *
        (g₂ 1 * (-(Real.cos (k * Real.pi * 1) / (k * Real.pi))) -
          g₂ 0 * (-(Real.cos (k * Real.pi * 0) / (k * Real.pi))) -
          ∫ z in (0 : ℝ)..1, g₃ z * (-(Real.cos (k * Real.pi * z) / (k * Real.pi)))) := by
    have h1 : (∫ z in (0 : ℝ)..1, g₁ z * -(Real.cos (k * Real.pi * z) / (k * Real.pi))) =
        -(1 / (k * Real.pi)) * ∫ z in (0 : ℝ)..1, g₁ z * Real.cos (k * Real.pi * z) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun z _ ↦ by ring
    have h2 : (∫ z in (0 : ℝ)..1, g₂ z * (Real.sin (k * Real.pi * z) / (k * Real.pi))) =
        (1 / (k * Real.pi)) * ∫ z in (0 : ℝ)..1, g₂ z * Real.sin (k * Real.pi * z) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun z _ ↦ by ring
    have h3 : (∫ z in (0 : ℝ)..1, g₃ z * -(Real.cos (k * Real.pi * z) / (k * Real.pi))) =
        -(1 / (k * Real.pi)) * ∫ z in (0 : ℝ)..1, g₃ z * Real.cos (k * Real.pi * z) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun z _ ↦ by ring
    rw [hibp1, show g 0 = 0 by simp [g], show g 1 = 0 by simp [g],
      zero_mul, zero_mul, sub_self, zero_sub, h1, hibp2,
      show Real.sin (k * Real.pi * 0) = 0 by simp, hsin1,
      zero_div, mul_zero, mul_zero, sub_self, zero_sub, h2, hibp3, h3]
    ring
  have hbnd_int :
      |g₂ 1 * (-(Real.cos (k * Real.pi * 1) / (k * Real.pi))) -
        g₂ 0 * (-(Real.cos (k * Real.pi * 0) / (k * Real.pi))) -
        ∫ z in (0 : ℝ)..1, g₃ z * (-(Real.cos (k * Real.pi * z) / (k * Real.pi)))| ≤
        8 * Real.pi ^ 2 / k := by
    have hg2_bnd : ∀ x : ℝ, |g₂ x| ≤ 2 * Real.pi ^ 2 := fun x ↦ by
      dsimp [g₂]; rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
    have hcos_bnd : ∀ x : ℝ, |-(Real.cos (k * Real.pi * x) / (k * Real.pi))| ≤
        1 / (k * Real.pi) := fun x ↦ by
      rw [abs_neg, abs_div, abs_of_pos (mul_pos hk_pos Real.pi_pos)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity)
    have hint3 : ‖∫ z in (0 : ℝ)..1, g₃ z * (-(Real.cos (k * Real.pi * z) / (k * Real.pi)))‖ ≤
        (4 * Real.pi ^ 2 / k) * (1 - 0) := by
      rw [← abs_of_nonneg (sub_nonneg.mpr zero_le_one)]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun z _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hg3_bnd : |g₃ z| ≤ 4 * Real.pi ^ 3 := by
        dsimp [g₃]; rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      calc
        |g₃ z| * |-(Real.cos (k * Real.pi * z) / (k * Real.pi))|
            ≤ (4 * Real.pi ^ 3) * (1 / (k * Real.pi)) :=
              mul_le_mul hg3_bnd (hcos_bnd z) (abs_nonneg _) (by positivity)
        _ = 4 * Real.pi ^ 2 / k := by field_simp [hk_pos.ne', Real.pi_ne_zero]
    rw [Real.norm_eq_abs] at hint3
    calc
      |g₂ 1 * (-(Real.cos (k * Real.pi * 1) / (k * Real.pi))) -
          g₂ 0 * (-(Real.cos (k * Real.pi * 0) / (k * Real.pi))) -
          ∫ z in (0 : ℝ)..1, g₃ z * (-(Real.cos (k * Real.pi * z) / (k * Real.pi)))|
          ≤ |g₂ 1 * (-(Real.cos (k * Real.pi * 1) / (k * Real.pi))) -
              g₂ 0 * (-(Real.cos (k * Real.pi * 0) / (k * Real.pi)))| +
              |∫ z in (0 : ℝ)..1, g₃ z * (-(Real.cos (k * Real.pi * z) / (k * Real.pi)))| :=
            abs_sub _ _
      _ ≤ |g₂ 1| * |-(Real.cos (k * Real.pi * 1) / (k * Real.pi))| +
            |g₂ 0| * |-(Real.cos (k * Real.pi * 0) / (k * Real.pi))| +
            (4 * Real.pi ^ 2 / k) * (1 - 0) := by
            gcongr; exact (abs_sub _ _).trans_eq (by simp [abs_mul])
      _ ≤ (2 * Real.pi ^ 2) * (1 / (k * Real.pi)) + (2 * Real.pi ^ 2) * (1 / (k * Real.pi)) +
            (4 * Real.pi ^ 2 / k) * (1 - 0) := by
            have := hg2_bnd 1; have := hg2_bnd 0
            have := hcos_bnd 1; have := hcos_bnd 0
            gcongr
      _ ≤ 8 * Real.pi ^ 2 / k := by
            have hpi_gt : (1 : ℝ) ≤ Real.pi := le_trans one_le_two Real.two_le_pi
            have hpos : 0 < 2 * Real.pi ^ 2 * k := by positivity
            have h1 : (2 * Real.pi ^ 2) * (1 / (k * Real.pi)) ≤ 2 * Real.pi ^ 2 / k := by
              rw [one_div, ← div_eq_mul_inv,
                div_le_div_iff₀ (mul_pos hk_pos Real.pi_pos) hk_pos]
              nlinarith [hpos, hpi_gt]
            have hsum : 8 * Real.pi ^ 2 / k =
                2 * Real.pi ^ 2 / k + 2 * Real.pi ^ 2 / k + 4 * Real.pi ^ 2 / k := by ring
            rw [sub_zero, mul_one]
            linarith
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    calc
      Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two
  change 2 * Real.sqrt 2 * |∫ z in (0 : ℝ)..1, g z * Real.sin (k * Real.pi * z)| ≤ 32 / k ^ 3
  rw [hint_eq, abs_mul, abs_neg, abs_of_pos (by positivity)]
  calc
    2 * Real.sqrt 2 * ((1 / (k * Real.pi) ^ 2) *
        |g₂ 1 * (-(Real.cos (k * Real.pi * 1) / (k * Real.pi))) -
          g₂ 0 * (-(Real.cos (k * Real.pi * 0) / (k * Real.pi))) -
          ∫ z in (0 : ℝ)..1, g₃ z * (-(Real.cos (k * Real.pi * z) / (k * Real.pi)))|)
        ≤ 2 * 2 * ((1 / (k * Real.pi) ^ 2) * (8 * Real.pi ^ 2 / k)) := by gcongr
    _ = 32 / k ^ 3 := by field_simp [hk_pos.ne', Real.pi_ne_zero]; ring

private lemma tsum_one_div_sq_le_two :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) ∧
      (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 2 := by
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)
  have hg_hasSum : HasSum g 2 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [g]
      · simp only [g, hn, ↓reduceIte, sub_nonneg]
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_succ n))]
    have hsum_eq : ∀ N : ℕ, 1 ≤ N → ∑ n ∈ Finset.range N, g n = 2 - 1 / (N : ℝ) := by
      intro N hN; obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hN
      induction M with
      | zero =>
        simp only [add_zero, Finset.sum_range_one, g, ↓reduceIte, Nat.cast_one, div_one]; norm_num
      | succ M ih =>
        rw [show 1 + (M + 1) = (1 + M) + 1 by omega, Finset.sum_range_succ, ih (by omega)]
        have hne : 1 + M ≠ 0 := by omega
        simp only [g, hne, ↓reduceIte]; push_cast; ring
    have htend : Filter.Tendsto (fun N : ℕ ↦ 2 - 1 / (N : ℝ)) Filter.atTop (𝓝 (2 - 0)) :=
      tendsto_const_nhds.sub tendsto_one_div_atTop_nhds_zero_nat
    rw [sub_zero] at htend
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact (hsum_eq N hN).symm
  have hle : ∀ n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ g n := by
    intro n; rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    · simp only [g, hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have halg : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
          1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hn_pos.ne', (by linarith : (n : ℝ) + 1 ≠ 0)]; ring
      rw [halg]; refine one_div_le_one_div_of_le (by positivity) ?_; push_cast; nlinarith
  have hsum : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hg_hasSum.summable
  exact ⟨hsum, (hsum.tsum_le_tsum hle hg_hasSum.summable).trans hg_hasSum.tsum_eq.le⟩

private lemma norm_errataSchrodingerUnitary_sub_groundMul_le {s : ℝ} (hs : 0 ≤ s) :
    ‖errataSchrodingerUnitary s (schrodingerGroundMulOp schrodingerGroundState) -
      schrodingerGroundMulOp schrodingerGroundState‖ ≤ 1024 * s := by
  let ψ : SchrodingerH := schrodingerGroundMulOp schrodingerGroundState
  let c : lp (fun _ : ℕ ↦ ℂ) 2 := errataSchrodingerHilbertBasis.repr ψ
  have hsq : ‖errataSchrodingerUnitary s ψ - ψ‖ ^ 2 ≤ (1024 * s) ^ 2 := by
    have hnorm_sq : ‖errataSchrodingerUnitary s ψ - ψ‖ ^ 2 =
        ∑' n : ℕ, ‖(errataSchrodingerPhase s n - 1) * c n‖ ^ (2 : ℝ) := by
      rw [← errataSchrodingerHilbertBasis.repr.norm_map, map_sub,
        lp.norm_eq_tsum_rpow (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      norm_num; refine tsum_congr fun n ↦ ?_
      simp only [errataSchrodingerUnitary, LinearIsometryEquiv.trans_apply,
        LinearIsometryEquiv.apply_symm_apply]
      dsimp only [c]
      have hc : ((lpSchrodingerPhase s (errataSchrodingerHilbertBasis.repr ψ) :
          lp (fun _ : ℕ ↦ ℂ) 2) : ℕ → ℂ) n =
          errataSchrodingerPhase s n * (errataSchrodingerHilbertBasis.repr ψ) n := rfl
      rw [hc, show errataSchrodingerPhase s n * (errataSchrodingerHilbertBasis.repr ψ) n -
        (errataSchrodingerHilbertBasis.repr ψ) n =
        (errataSchrodingerPhase s n - 1) * (errataSchrodingerHilbertBasis.repr ψ) n by ring,
        norm_mul, mul_pow]
    obtain ⟨hsum_inv, htsum_inv⟩ := tsum_one_div_sq_le_two
    have hterm : ∀ n : ℕ, ‖(errataSchrodingerPhase s n - 1) * c n‖ ^ (2 : ℝ) ≤
        (2048 * Real.pi ^ 4 * s ^ 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      intro n
      have hphase_bnd : ‖errataSchrodingerPhase s n - 1‖ ≤ errataSchrodingerEigVal n * s := by
        have harg : -Complex.I * ((errataSchrodingerEigVal n * s : ℝ) : ℂ) =
            ((-(errataSchrodingerEigVal n * s) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [errataSchrodingerPhase, harg]
        calc
          ‖Complex.exp (((-(errataSchrodingerEigVal n * s) : ℝ) : ℂ) * Complex.I) - 1‖
              ≤ |-(errataSchrodingerEigVal n * s)| := norm_exp_ofReal_mul_I_sub_one_le _
          _ = errataSchrodingerEigVal n * s := by
              rw [abs_neg]; exact abs_of_nonneg (mul_nonneg (sq_nonneg _) hs)
      have hk : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hprod_bnd : ‖(errataSchrodingerPhase s n - 1) * c n‖ ≤
          32 * Real.pi ^ 2 * s / ((n + 1 : ℕ) : ℝ) := by
        rw [norm_mul]
        calc
          ‖errataSchrodingerPhase s n - 1‖ * ‖c n‖
              ≤ (errataSchrodingerEigVal n * s) * (32 / ((n + 1 : ℕ) : ℝ) ^ 3) :=
                mul_le_mul hphase_bnd (fourier_coeff_groundMul_bound n) (norm_nonneg _)
                  (mul_nonneg (sq_nonneg _) hs)
          _ = 32 * Real.pi ^ 2 * s / ((n + 1 : ℕ) : ℝ) := by
                rw [errataSchrodingerEigVal, mul_pow]; field_simp [hk]
      calc
        ‖(errataSchrodingerPhase s n - 1) * c n‖ ^ (2 : ℝ)
            ≤ (32 * Real.pi ^ 2 * s / ((n + 1 : ℕ) : ℝ)) ^ (2 : ℝ) :=
              Real.rpow_le_rpow (norm_nonneg _) hprod_bnd (by norm_num)
        _ = (1024 * Real.pi ^ 4 * s ^ 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
              rw [← Real.rpow_natCast]; norm_num; field_simp [hk]; ring
        _ ≤ (2048 * Real.pi ^ 4 * s ^ 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) := by
              gcongr; norm_num
    have hsum_lhs : Summable fun n : ℕ ↦ ‖(errataSchrodingerPhase s n - 1) * c n‖ ^ (2 : ℝ) :=
      Summable.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hterm
        (hsum_inv.mul_left _)
    rw [hnorm_sq]
    calc
      (∑' n : ℕ, ‖(errataSchrodingerPhase s n - 1) * c n‖ ^ (2 : ℝ))
          ≤ ∑' n : ℕ, (2048 * Real.pi ^ 4 * s ^ 2) * ((1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) :=
            hsum_lhs.tsum_le_tsum hterm (hsum_inv.mul_left _)
      _ = (2048 * Real.pi ^ 4 * s ^ 2) * ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 :=
            tsum_mul_left
      _ ≤ (2048 * Real.pi ^ 4 * s ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left htsum_inv (by positivity)
      _ ≤ (1024 * s) ^ 2 := by
            have hpi_le : Real.pi ≤ 4 := Real.pi_le_four
            have hpi4 : Real.pi ^ 4 ≤ 4 ^ 4 := by gcongr
            nlinarith [sq_nonneg s]
  nlinarith [norm_nonneg (errataSchrodingerUnitary s ψ - ψ)]

private lemma affineKolmogorovWidth_pair_ge_half_dist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x y : E) :
    (1 / 2 : ℝ) * ‖x - y‖ ≤ affineKolmogorovWidth ℝ ({x, y} : Set E) 0 := by
  have hbdd : Bornology.IsBounded ({x, y} : Set E) := by simp
  rw [affineKolmogorovWidth_zero ℝ hbdd]
  refine le_csInf ⟨worstSetApproxError ({x, y} : Set E) {0}, 0, rfl⟩ ?_
  rintro _ ⟨c, rfl⟩
  have hbdd_c := bddAbove_image_infDist_of_isBounded hbdd ({c} : Set E)
  have hx : ‖x - c‖ ≤ worstSetApproxError ({x, y} : Set E) {c} := by
    have h := infDist_le_worstSetApproxError hbdd_c (by simp : x ∈ ({x, y} : Set E))
    rwa [Metric.infDist_singleton, dist_eq_norm] at h
  have hy : ‖y - c‖ ≤ worstSetApproxError ({x, y} : Set E) {c} := by
    have h := infDist_le_worstSetApproxError hbdd_c (by simp : y ∈ ({x, y} : Set E))
    rwa [Metric.infDist_singleton, dist_eq_norm] at h
  have htri : ‖x - y‖ ≤ ‖x - c‖ + ‖y - c‖ := by
    calc ‖x - y‖ = ‖(x - c) - (y - c)‖ := by abel_nf
      _ ≤ ‖x - c‖ + ‖y - c‖ := norm_sub_le _ _
  linarith

private lemma affineKolmogorovWidth_symm_pair_eq_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x : E} (hx : ‖x‖ = 1) :
    affineKolmogorovWidth ℝ ({x, -x} : Set E) 0 = 1 := by
  refine le_antisymm ?_ ?_
  · refine affineKolmogorovWidth_zero_le_of_subset_closedBall ℝ (c := 0) zero_le_one ?_
    rintro z (rfl | rfl) <;> simp [hx]
  · have h := affineKolmogorovWidth_pair_ge_half_dist x (-x)
    have h2x : ‖x - -x‖ = 2 := by
      rw [sub_neg_eq_add, ← two_smul ℝ x, norm_smul, Real.norm_ofNat, hx, mul_one]
    linarith

/-- **Counterexample to Corollary 2 (`dn_schrodinger`, lines 657–664) with $\|\mu\|_{L^2(0, 1)}$**:
taking $\mu(z) = \sqrt{2}\sin(\pi z)$ (`‖μ‖_{L^2} = 1`), initial state $\phi_0 = \phi_1$
(`‖φ₀‖ = 1`), $r = 1$, $T = 10^{-4}$ (so $T < 1/(\|\mu\|_{L^2}^2 r^2)$), and the two-point control
set $K = \{u_+, u_-\} \subseteq L^2(0, T)$ with $u_\pm(t) = \pm 1/\sqrt{T}$ (`‖u_\pm‖_{L^2} = 1`),
we have $d_0(K)_{L^2(0, T)} = 1$ so the Corollary 2 upper bound with $\|\mu\|_{L^2}$ equals
$\frac{1}{99} < \frac{102}{10000}$, whereas the terminal reachable set $\mathcal{R}_T(\phi_0) =
\{\phi_T(u_+), \phi_T(u_-)\}$ satisfies $d_0(\mathcal{R}_T(\phi_0))_H > \frac{102}{10000}$. -/
theorem corollary2_dn_schrodinger_false_with_L2Norm :
    ‖memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu‖ = 1 ∧
      ‖schrodingerGroundState‖ = 1 ∧
      (∀ u ∈
          ({Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) / 10000)))
              (1 / Real.sqrt ((1 : ℝ) / 10000)),
            Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) / 10000)))
              (-(1 / Real.sqrt ((1 : ℝ) / 10000)))} :
            Set (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) / 10000))))),
        ‖u‖ ≤ (1 : ℝ)) ∧
      (1 : ℝ) / 10000 <
        1 / (‖memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu‖ ^ 2 * (1 : ℝ) ^ 2) ∧
      ‖memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu‖ * ‖schrodingerGroundState‖ *
          Real.sqrt ((1 : ℝ) / 10000) *
          affineKolmogorovWidth ℝ
            ({Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) / 10000)))
                (1 / Real.sqrt ((1 : ℝ) / 10000)),
              Lp.const 2 (volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) / 10000)))
                (-(1 / Real.sqrt ((1 : ℝ) / 10000)))} :
              Set (Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) ((1 : ℝ) / 10000))))) 0 +
        (‖memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu‖ ^ 2 *
            ‖schrodingerGroundState‖ * ((1 : ℝ) / 10000) * (1 : ℝ) ^ 2) /
          (1 - ‖memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu‖ *
            Real.sqrt ((1 : ℝ) / 10000) * 1) <
        affineKolmogorovWidth ℝ
          ({volterraTrajectory schrodingerSemigroup (schrodingerGroundMulOp.restrictScalars ℝ)
              schrodingerGroundState (fun _ ↦ 1 / Real.sqrt ((1 : ℝ) / 10000))
              ((1 : ℝ) / 10000),
            volterraTrajectory schrodingerSemigroup (schrodingerGroundMulOp.restrictScalars ℝ)
              schrodingerGroundState (fun _ ↦ -(1 / Real.sqrt ((1 : ℝ) / 10000)))
              ((1 : ℝ) / 10000)} :
            Set SchrodingerH) 0 := by
  let T : ℝ := (1 : ℝ) / 10000
  let r : ℝ := 1
  let μNorm : ℝ := ‖memLp_schrodingerGroundMu_real.toLp schrodingerGroundMu‖
  let uPlus : ℝ → ℝ := fun _ ↦ 1 / Real.sqrt T
  let uMinus : ℝ → ℝ := fun _ ↦ -(1 / Real.sqrt T)
  let uPlusLp : Lp ℝ 2 (volume.restrict (Set.Ioo 0 T)) :=
    Lp.const 2 (volume.restrict (Set.Ioo 0 T)) (1 / Real.sqrt T)
  let uMinusLp : Lp ℝ 2 (volume.restrict (Set.Ioo 0 T)) :=
    Lp.const 2 (volume.restrict (Set.Ioo 0 T)) (-(1 / Real.sqrt T))
  let K : Set (Lp ℝ 2 (volume.restrict (Set.Ioo 0 T))) := {uPlusLp, uMinusLp}
  let B_R : SchrodingerH →L[ℝ] SchrodingerH := schrodingerGroundMulOp.restrictScalars ℝ
  let φTPlus : SchrodingerH :=
    volterraTrajectory schrodingerSemigroup B_R schrodingerGroundState uPlus T
  let φTMinus : SchrodingerH :=
    volterraTrajectory schrodingerSemigroup B_R schrodingerGroundState uMinus T
  change μNorm = 1 ∧ ‖schrodingerGroundState‖ = 1 ∧
      (∀ u ∈ K, ‖u‖ ≤ r) ∧ T < 1 / (μNorm ^ 2 * r ^ 2) ∧
      μNorm * ‖schrodingerGroundState‖ * Real.sqrt T * affineKolmogorovWidth ℝ K 0 +
        (μNorm ^ 2 * ‖schrodingerGroundState‖ * T * r ^ 2) /
          (1 - μNorm * Real.sqrt T * r) <
        affineKolmogorovWidth ℝ ({φTPlus, φTMinus} : Set SchrodingerH) 0
  have hT_pos : 0 < T := by norm_num [T]
  have hfin : Fact (volume.restrict (Set.Ioo 0 T) Set.univ < ⊤) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; exact ENNReal.ofReal_lt_top⟩
  have huPlus_norm : ‖uPlusLp‖ = 1 := by
    have hsq : ‖uPlusLp‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun t ↦ inner ℝ ((uPlusLp : ℝ → ℝ) t) ((uPlusLp : ℝ → ℝ) t)) =ᵐ[
          volume.restrict (Set.Ioo 0 T)] fun _ ↦ (1 / Real.sqrt T) ^ 2 := by
        filter_upwards [Lp.coeFn_const (p := 2) (μ := volume.restrict (Set.Ioo 0 T))
          (1 / Real.sqrt T)] with t ht
        dsimp only [uPlusLp]; rw [ht]
        simp [sq, abs_of_nonneg (Real.sqrt_nonneg T)]
      rw [integral_congr_ae hae, integral_const]
      simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hT_pos.le, smul_eq_mul,
        Real.sq_sqrt hT_pos.le, mul_inv_cancel₀ hT_pos.ne']
    nlinarith [norm_nonneg uPlusLp]
  have huMinus_eq : uMinusLp = -uPlusLp := by
    apply Lp.ext_iff.mpr
    filter_upwards
      [Lp.coeFn_const (p := 2) (μ := volume.restrict (Set.Ioo 0 T)) (-(1 / Real.sqrt T)),
       Lp.coeFn_const (p := 2) (μ := volume.restrict (Set.Ioo 0 T)) (1 / Real.sqrt T),
       Lp.coeFn_neg uPlusLp] with t hm hp hneg
    rw [hm, hneg, Pi.neg_apply, hp]; rfl
  have hdK : affineKolmogorovWidth ℝ K 0 = 1 := by
    have hK_eq : K = {uPlusLp, -uPlusLp} := by simp [K, huMinus_eq]
    rw [hK_eq]; exact affineKolmogorovWidth_symm_pair_eq_one huPlus_norm
  have hμNorm : μNorm = 1 := norm_schrodingerGroundMu_L2
  have hφ0Norm : ‖schrodingerGroundState‖ = 1 := norm_schrodingerGroundState
  have hsqrtT : Real.sqrt T = 1 / 100 := by
    have : T = (1 / 100 : ℝ) ^ 2 := by norm_num [T]
    rw [this, Real.sqrt_sq (by norm_num)]
  refine ⟨hμNorm, hφ0Norm, ?_, ?_, ?_⟩
  · rintro u (rfl | rfl)
    · rw [huPlus_norm]
    · rw [huMinus_eq, norm_neg, huPlus_norm]
  · norm_num [T, r, hμNorm]
  · have hrhs_lt :
        μNorm * ‖schrodingerGroundState‖ * Real.sqrt T * affineKolmogorovWidth ℝ K 0 +
          (μNorm ^ 2 * ‖schrodingerGroundState‖ * T * r ^ 2) /
            (1 - μNorm * Real.sqrt T * r) < 102 / 10000 := by
      rw [hμNorm, hφ0Norm, hdK, hsqrtT]; norm_num [T, r]
    have hBR_norm : ‖B_R‖ ≤ Real.sqrt 2 :=
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦
        schrodingerGroundMulOp.le_opNorm x).trans norm_schrodingerGroundMulOp_le
    have huPlus_mem : MemLp uPlus 2 (volume.restrict (Set.Ioo 0 T)) :=
      memLp_const (1 / Real.sqrt T)
    have huMinus_mem : MemLp uMinus 2 (volume.restrict (Set.Ioo 0 T)) :=
      memLp_const (-(1 / Real.sqrt T))
    have huPlus_eLp : eLpNorm uPlus 2 (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal 1 := by
      have hconst : uPlusLp = huPlus_mem.toLp uPlus := by
        apply Lp.ext_iff.mpr
        filter_upwards [Lp.coeFn_const (p := 2) (μ := volume.restrict (Set.Ioo 0 T))
          (1 / Real.sqrt T), huPlus_mem.coeFn_toLp] with t h1 h2; rw [h1, h2]; rfl
      have heq : eLpNorm uPlus 2 (volume.restrict (Set.Ioo 0 T)) = ENNReal.ofReal ‖uPlusLp‖ := by
        rw [hconst, Lp.norm_toLp, ENNReal.ofReal_toReal huPlus_mem.eLpNorm_lt_top.ne]
      rw [heq, huPlus_norm]
    have huMinus_eLp : eLpNorm uMinus 2 (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal 1 := by
      have hconst : uMinusLp = huMinus_mem.toLp uMinus := by
        apply Lp.ext_iff.mpr
        filter_upwards [Lp.coeFn_const (p := 2) (μ := volume.restrict (Set.Ioo 0 T))
          (-(1 / Real.sqrt T)), huMinus_mem.coeFn_toLp] with t h1 h2; rw [h1, h2]; rfl
      have heq : eLpNorm uMinus 2 (volume.restrict (Set.Ioo 0 T)) = ENNReal.ofReal ‖uMinusLp‖ := by
        rw [hconst, Lp.norm_toLp, ENNReal.ofReal_toReal huMinus_mem.eLpNorm_lt_top.ne]
      rw [heq, huMinus_eq, norm_neg, huPlus_norm]
    have hV1_anti : volterraTerm schrodingerSemigroup B_R schrodingerGroundState uMinus 1 T =
        -volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus 1 T := by
      have huMinus_fn : uMinus = (-1 : ℝ) • uPlus := by ext t; simp [uMinus, uPlus]
      rw [huMinus_fn, volterraTerm_one_smul]; simp
    have hsqrt2_lt : Real.sqrt 2 < 2 := by
      calc
        Real.sqrt 2 < Real.sqrt (2 ^ 2) := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
        _ = 2 := Real.sqrt_sq zero_le_two
    have htail_bound : ∀ (w : ℝ → ℝ) (hw_mem : MemLp w 2 (volume.restrict (Set.Ioo 0 T))),
        eLpNorm w 2 (volume.restrict (Set.Ioo 0 T)) ≤ ENNReal.ofReal 1 →
        ‖∑' k : ℕ, volterraTerm schrodingerSemigroup B_R schrodingerGroundState w (k + 2) T‖ ≤
          3 / 10000 := by
      intro w hw_mem hw
      have hw_toReal : (eLpNorm w 2 (volume.restrict (Set.Ioo 0 T))).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
      have hterm_le : ∀ k : ℕ,
          ‖volterraTerm schrodingerSemigroup B_R schrodingerGroundState w (k + 2) T‖ ≤
            (Real.sqrt 2 * Real.sqrt T) ^ (k + 2) := by
        intro k
        have h := norm_volterraTerm_le_pow (S := schrodingerSemigroup) (B := B_R)
          schrodingerSemigroup_hasGrowthBound schrodingerGroundState hw_mem (k + 2)
          ⟨hT_pos.le, le_rfl⟩
        rw [zero_mul, Real.exp_zero, one_mul, hφ0Norm, one_mul, one_mul, one_mul] at h
        refine h.trans (pow_le_pow_left₀ (by positivity) ?_ (k + 2))
        calc
          ‖B_R‖ * Real.sqrt T * (eLpNorm w 2 (volume.restrict (Set.Ioo 0 T))).toReal
              ≤ (Real.sqrt 2 * Real.sqrt T) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hBR_norm (Real.sqrt_nonneg T)) hw_toReal
                  ENNReal.toReal_nonneg (by positivity)
          _ = Real.sqrt 2 * Real.sqrt T := mul_one _
      have hq_nn : 0 ≤ Real.sqrt 2 * Real.sqrt T := by positivity
      have hq_lt : Real.sqrt 2 * Real.sqrt T < 1 := by rw [hsqrtT]; linarith
      have hgeom : Summable fun k : ℕ ↦ (Real.sqrt 2 * Real.sqrt T) ^ (k + 2) :=
        (summable_geometric_of_lt_one hq_nn hq_lt).comp_injective (add_left_injective 2)
      have hgeom_eq :
          (∑' k : ℕ, (Real.sqrt 2 * Real.sqrt T) ^ (k + 2)) =
            (Real.sqrt 2 * Real.sqrt T) ^ 2 / (1 - Real.sqrt 2 * Real.sqrt T) := by
        have hshift : (fun k : ℕ ↦ (Real.sqrt 2 * Real.sqrt T) ^ (k + 2)) =
            fun k : ℕ ↦ (Real.sqrt 2 * Real.sqrt T) ^ 2 * (Real.sqrt 2 * Real.sqrt T) ^ k := by
          ext k; ring
        rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt]; ring
      calc
        ‖∑' k : ℕ, volterraTerm schrodingerSemigroup B_R schrodingerGroundState w (k + 2) T‖
            ≤ ∑' k : ℕ,
                ‖volterraTerm schrodingerSemigroup B_R schrodingerGroundState w (k + 2) T‖ :=
              norm_tsum_le_tsum_norm
                (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom)
        _ ≤ ∑' k : ℕ, (Real.sqrt 2 * Real.sqrt T) ^ (k + 2) :=
              (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom).tsum_le_tsum
                hterm_le hgeom
        _ = (Real.sqrt 2 * Real.sqrt T) ^ 2 / (1 - Real.sqrt 2 * Real.sqrt T) := hgeom_eq
        _ ≤ 3 / 10000 := by
              have hsq2 : (Real.sqrt 2 * Real.sqrt T) ^ 2 = 2 * T := by
                rw [mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hT_pos.le]
              rw [hsq2, hsqrtT]
              have hden : 98 / 100 < 1 - Real.sqrt 2 * (1 / 100) := by linarith
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]; norm_num [T]; linarith
    have hV1_approx :
        ‖volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus 1 T -
          Real.sqrt T • B_R schrodingerGroundState‖ ≤ 11 / 10000 := by
      rw [volterraTerm_one]
      have hsmul : Real.sqrt T • B_R schrodingerGroundState =
          (1 / Real.sqrt T) • ∫ _ in (0 : ℝ)..T, B_R schrodingerGroundState := by
        rw [intervalIntegral.integral_const, sub_zero, smul_smul, one_div_mul_eq_div, Real.div_sqrt]
      have hint_eq : (∫ σ in (0 : ℝ)..T,
          uPlus σ • schrodingerSemigroup.realOperator (T - σ)
            (B_R (schrodingerSemigroup.realOperator σ schrodingerGroundState))) =
          (1 / Real.sqrt T) • ∫ σ in (0 : ℝ)..T,
            schrodingerSemigroup.realOperator (T - σ)
              (B_R (schrodingerSemigroup.realOperator σ schrodingerGroundState)) := by
        simp only [uPlus]; rw [intervalIntegral.integral_smul]
      rw [hint_eq, hsmul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hpt_bnd : ∀ σ ∈ Set.Icc (0 : ℝ) T,
          ‖schrodingerSemigroup.realOperator (T - σ)
              (B_R (schrodingerSemigroup.realOperator σ schrodingerGroundState)) -
            B_R schrodingerGroundState‖ ≤ 1056 * T := by
        intro σ hσ
        rw [schrodingerSemigroup_realOperator_of_nonneg (sub_nonneg.mpr hσ.2),
          schrodingerSemigroup_realOperator_of_nonneg hσ.1, errataSchrodingerUnitary_groundState]
        have hBR_eq : B_R (errataSchrodingerPhase σ 0 • schrodingerGroundState) =
            errataSchrodingerPhase σ 0 • B_R schrodingerGroundState :=
          schrodingerGroundMulOp.map_smul _ _
        rw [hBR_eq, map_smul]
        let ψ : SchrodingerH := B_R schrodingerGroundState
        have hsplit : errataSchrodingerPhase σ 0 • errataSchrodingerUnitary (T - σ) ψ - ψ =
            errataSchrodingerPhase σ 0 • (errataSchrodingerUnitary (T - σ) ψ - ψ) +
              (errataSchrodingerPhase σ 0 - 1) • ψ := by rw [smul_sub, sub_smul, one_smul]; abel
        rw [hsplit]
        have h1 : ‖errataSchrodingerPhase σ 0 • (errataSchrodingerUnitary (T - σ) ψ - ψ)‖ ≤
            1024 * (T - σ) := by
          rw [norm_smul, norm_errataSchrodingerPhase, one_mul]
          exact norm_errataSchrodingerUnitary_sub_groundMul_le (sub_nonneg.mpr hσ.2)
        have h2 : ‖(errataSchrodingerPhase σ 0 - 1) • ψ‖ ≤ 32 * σ := by
          rw [norm_smul]
          have hph : ‖errataSchrodingerPhase σ 0 - 1‖ ≤ errataSchrodingerEigVal 0 * σ := by
            have harg : -Complex.I * ((errataSchrodingerEigVal 0 * σ : ℝ) : ℂ) =
                ((-(errataSchrodingerEigVal 0 * σ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [errataSchrodingerPhase, harg]
            calc
              ‖Complex.exp (((-(errataSchrodingerEigVal 0 * σ) : ℝ) : ℂ) * Complex.I) - 1‖
                  ≤ |-(errataSchrodingerEigVal 0 * σ)| := norm_exp_ofReal_mul_I_sub_one_le _
              _ = errataSchrodingerEigVal 0 * σ := by
                  rw [abs_neg]; exact abs_of_nonneg (mul_nonneg (sq_nonneg _) hσ.1)
          have hψ_le : ‖ψ‖ ≤ 2 := by
            calc
              ‖ψ‖ = ‖schrodingerGroundMulOp schrodingerGroundState‖ := rfl
              _ ≤ ‖schrodingerGroundMulOp‖ * ‖schrodingerGroundState‖ :=
                schrodingerGroundMulOp.le_opNorm _
              _ ≤ Real.sqrt 2 * 1 := by
                rw [hφ0Norm]
                exact mul_le_mul_of_nonneg_right norm_schrodingerGroundMulOp_le zero_le_one
              _ ≤ 2 := by linarith
          have heig0 : errataSchrodingerEigVal 0 ≤ 16 := by
            rw [errataSchrodingerEigVal]; norm_num
            have hpi : Real.pi ≤ 4 := Real.pi_le_four; nlinarith [Real.pi_pos]
          calc
            ‖errataSchrodingerPhase σ 0 - 1‖ * ‖ψ‖ ≤ (errataSchrodingerEigVal 0 * σ) * 2 :=
              mul_le_mul hph hψ_le (norm_nonneg _) (mul_nonneg (sq_nonneg _) hσ.1)
            _ ≤ (16 * σ) * 2 := by nlinarith [hσ.1]
            _ = 32 * σ := by ring
        calc
          ‖errataSchrodingerPhase σ 0 • (errataSchrodingerUnitary (T - σ) ψ - ψ) +
              (errataSchrodingerPhase σ 0 - 1) • ψ‖
              ≤ ‖errataSchrodingerPhase σ 0 • (errataSchrodingerUnitary (T - σ) ψ - ψ)‖ +
                  ‖(errataSchrodingerPhase σ 0 - 1) • ψ‖ := norm_add_le _ _
          _ ≤ 1024 * (T - σ) + 32 * σ := add_le_add h1 h2
          _ ≤ 1056 * T := by linarith [hσ.1, hσ.2]
      have hint_norm :
          ‖∫ σ in (0 : ℝ)..T,
              (schrodingerSemigroup.realOperator (T - σ)
                  (B_R (schrodingerSemigroup.realOperator σ schrodingerGroundState)) -
                B_R schrodingerGroundState)‖ ≤ (1056 * T) * (T - 0) := by
        rw [← abs_of_nonneg (sub_nonneg.mpr hT_pos.le)]
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ by
          rw [Set.uIoc_of_le hT_pos.le] at hσ
          exact hpt_bnd σ ⟨hσ.1.le, hσ.2⟩
      have hcont1 : Continuous fun σ : ℝ ↦
          schrodingerSemigroup.realOperator (T - σ)
            (B_R (schrodingerSemigroup.realOperator σ schrodingerGroundState)) := by
        simp only [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
        have hcomp : Continuous fun σ : ℝ ↦
            errataSchrodingerUnitary (T - σ).toNNReal
              (B_R (errataSchrodingerUnitary σ.toNNReal schrodingerGroundState)) := by
          have heq : (fun σ : ℝ ↦ errataSchrodingerUnitary (T - σ).toNNReal
              (B_R (errataSchrodingerUnitary σ.toNNReal schrodingerGroundState))) =
              fun σ : ℝ ↦ errataSchrodingerPhase (σ.toNNReal : ℝ) 0 •
                errataSchrodingerUnitary (T - σ).toNNReal (B_R schrodingerGroundState) := by
            ext σ; rw [errataSchrodingerUnitary_groundState]
            have hBR_eq : B_R (errataSchrodingerPhase (σ.toNNReal : ℝ) 0 • schrodingerGroundState) =
                errataSchrodingerPhase (σ.toNNReal : ℝ) 0 • B_R schrodingerGroundState :=
              schrodingerGroundMulOp.map_smul _ _
            rw [hBR_eq, map_smul]
          rw [heq]
          have hph_cont : Continuous fun σ : ℝ ↦ errataSchrodingerPhase (σ.toNNReal : ℝ) 0 := by
            unfold errataSchrodingerPhase; fun_prop
          exact hph_cont.smul
            ((continuous_errataSchrodingerUnitary_apply _).comp
              (continuous_subtype_val.comp
                (continuous_real_toNNReal.comp (continuous_const.sub continuous_id))))
        exact hcomp.congr fun σ ↦ by
          simp [schrodingerSemigroup, schrodingerContractionSemigroup]; rfl
      rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 T)
        (continuous_const.intervalIntegrable 0 T)]
      calc
        (1 / Real.sqrt T) *
            ‖∫ σ in (0 : ℝ)..T,
                (schrodingerSemigroup.realOperator (T - σ)
                    (B_R (schrodingerSemigroup.realOperator σ schrodingerGroundState)) -
                  B_R schrodingerGroundState)‖
            ≤ (1 / Real.sqrt T) * ((1056 * T) * (T - 0)) :=
              mul_le_mul_of_nonneg_left hint_norm (by positivity)
        _ ≤ 11 / 10000 := by rw [hsqrtT]; norm_num [T]
    have hdiff_eq : φTPlus - φTMinus =
        (2 : ℝ) • volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus 1 T +
          ((∑' k : ℕ,
              volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus (k + 2) T) -
            (∑' k : ℕ,
              volterraTerm schrodingerSemigroup B_R schrodingerGroundState uMinus (k + 2) T)) := by
      have hplus := volterraTrajectory_eq_realOperator_add_tsum schrodingerSemigroup B_R
        schrodingerGroundState huPlus_mem ⟨hT_pos.le, le_rfl⟩
      have hminus := volterraTrajectory_eq_realOperator_add_tsum schrodingerSemigroup B_R
        schrodingerGroundState huMinus_mem ⟨hT_pos.le, le_rfl⟩
      have hsum_p : Summable fun k : ℕ ↦
          volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus (k + 1) T :=
        ((summable_norm_volterraTerm schrodingerSemigroup B_R schrodingerGroundState
          huPlus_mem ⟨hT_pos.le, le_rfl⟩).of_norm).comp_injective (add_left_injective 1)
      have hsum_m : Summable fun k : ℕ ↦
          volterraTerm schrodingerSemigroup B_R schrodingerGroundState uMinus (k + 1) T :=
        ((summable_norm_volterraTerm schrodingerSemigroup B_R schrodingerGroundState
          huMinus_mem ⟨hT_pos.le, le_rfl⟩).of_norm).comp_injective (add_left_injective 1)
      dsimp only [φTPlus, φTMinus]
      rw [hplus, hminus, hsum_p.tsum_eq_zero_add, hsum_m.tsum_eq_zero_add, hV1_anti, two_smul]
      abel
    have hV1_lb : 111 / 10000 <
        ‖volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus 1 T‖ := by
      have hmain : 122 / 100 < Real.sqrt (3 / 2) := by
        calc
          (122 / 100 : ℝ) = Real.sqrt ((122 / 100) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
          _ < Real.sqrt (3 / 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsmul_norm : ‖Real.sqrt T • B_R schrodingerGroundState‖ =
          Real.sqrt T * Real.sqrt (3 / 2) := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg T)]
        exact congrArg (Real.sqrt T * ·) norm_schrodingerGroundMulOp_groundState
      have htri : ‖Real.sqrt T • B_R schrodingerGroundState‖ ≤
          ‖volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus 1 T‖ +
            ‖volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus 1 T -
              Real.sqrt T • B_R schrodingerGroundState‖ := by
        calc
          ‖Real.sqrt T • B_R schrodingerGroundState‖
              = ‖volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus 1 T -
                  (volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus 1 T -
                    Real.sqrt T • B_R schrodingerGroundState)‖ := by abel_nf
          _ ≤ _ := norm_sub_le _ _
      have hprod : (122 / 10000 : ℝ) < Real.sqrt T * Real.sqrt (3 / 2) := by
        rw [hsqrtT]; linarith
      linarith [htri, hV1_approx, hprod, hsmul_norm]
    have hdiff_lb : 216 / 10000 < ‖φTPlus - φTMinus‖ := by
      have htail_p := htail_bound uPlus huPlus_mem huPlus_eLp
      have htail_m := htail_bound uMinus huMinus_mem huMinus_eLp
      have heq : (2 : ℝ) • volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus 1 T =
          (φTPlus - φTMinus) -
            ((∑' k : ℕ,
                volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus (k + 2) T) -
              (∑' k : ℕ,
                volterraTerm schrodingerSemigroup B_R schrodingerGroundState uMinus (k + 2) T)) :=
        by rw [hdiff_eq]; abel
      have htri1 := norm_sub_le (φTPlus - φTMinus)
        ((∑' k : ℕ,
            volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus (k + 2) T) -
          (∑' k : ℕ,
            volterraTerm schrodingerSemigroup B_R schrodingerGroundState uMinus (k + 2) T))
      have htri2 := norm_sub_le
        (∑' k : ℕ, volterraTerm schrodingerSemigroup B_R schrodingerGroundState uPlus (k + 2) T)
        (∑' k : ℕ, volterraTerm schrodingerSemigroup B_R schrodingerGroundState uMinus (k + 2) T)
      rw [← heq, norm_smul, Real.norm_ofNat] at htri1
      linarith
    have hwidth_lb : 108 / 10000 <
        affineKolmogorovWidth ℝ ({φTPlus, φTMinus} : Set SchrodingerH) 0 := by
      linarith [affineKolmogorovWidth_pair_ge_half_dist φTPlus φTMinus]
    linarith

end SchrodingerCounterexamples

end Papers.arxiv_2403_06029

end
