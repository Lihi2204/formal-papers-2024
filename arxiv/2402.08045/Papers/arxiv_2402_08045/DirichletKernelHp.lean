module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. B. Aleksandrov, V. V. Peller,
   "Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1",
   arXiv:2402.08045, https://arxiv.org/abs/2402.08045. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.08045/README.md.
-/

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2402_08045.TrigPolyLp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# $H^p$ Norms of the Analytic Dirichlet Kernel

This module formalizes Section 5 (`\label{analDir}`) of A. B. Aleksandrov and V. V. Peller,
*Triangular projection on $\boldsymbol{S}_p,~0<p<1$, as $\boldsymbol{p}$ approaches 1*
(`arXiv:2402.08045`), establishing sharp two-sided estimates for the $H^p$ quasinorms of the
analytic Dirichlet kernel $D_n^+(z) = \sum_{j=0}^{n-1} z^j$, together with the dyadic comparison
estimates used in Section 6 (`\label{povedenie}`).

## Main declarations

* `Papers.«arxiv-2402.08045».diskDirichletKernelPlus`,
  `Papers.«arxiv-2402.08045».memDiskHardySpace_diskDirichletKernelPlus`,
  `Papers.«arxiv-2402.08045».diskIntegralMeanLp_one_diskDirichletKernelPlus`,
  `Papers.«arxiv-2402.08045».iSup_diskIntegralMeanLp_diskDirichletKernelPlus`:
  analytic extension of $D_n^+$ to $\mathbb{C}$ and identification of its unit-disc Hardy space
  $H^p(\mathbb{D})$ quasinorm with `circleLpQuasinorm p (dirichletKernelPlus n)`.
* `Papers.«arxiv-2402.08045».circleLpQuasinorm_dirichletKernelPlus_one`,
  `Papers.«arxiv-2402.08045».one_le_circleLpQuasinorm_dirichletKernelPlus`:
  base case $\|D_1^+\|_{H^p} = 1$ and lower bound $\|D_n^+\|_{H^p} \ge 1$ for all $p > 0$ and
  $n \ge 1$.
* `Papers.«arxiv-2402.08045».circleLpPow_dirichletKernelPlus_le`,
  `Papers.«arxiv-2402.08045».circleLpQuasinorm_dirichletKernelPlus_one_le`,
  `Papers.«arxiv-2402.08045».circleLpQuasinorm_le_one`,
  `Papers.«arxiv-2402.08045».circleLpQuasinorm_dirichletKernelPlus_le`:
  the $p$-th power upper bound `(1 - p)⁻¹`, the $H^1$ logarithmic bound `log (5 * n)`, monotonicity
  in $p \in (0, 1]$, and the combined upper estimate of Theorem 5.1.
* `Papers.«arxiv-2402.08045».le_circleLpPow_dirichletKernelPlus`,
  `Papers.«arxiv-2402.08045».le_circleLpQuasinorm_dirichletKernelPlus`,
  `Papers.«arxiv-2402.08045».circleLpQuasinorm_dirichletKernelPlus_bounds`,
  `Papers.«arxiv-2402.08045».circleLpQuasinorm_dirichletKernelPlus_one_bounds`:
  the sharp lower estimate, Theorem 5.1 (`\label{Dn+Hp}`, `\label{sdvukhstoron}`), and its $p = 1$
  counterpart.
* `Papers.«arxiv-2402.08045».exists_const_dirichletKernelPlus_dyadic_le`,
  `Papers.«arxiv-2402.08045».exists_const_dirichletKernelPlus_natLog_le`:
  uniform dyadic comparison estimates for Section 6.

## Source correspondence

* `\label{analDir}`: `diskDirichletKernelPlus` and Hardy-space bridge.
* `\label{1p}`: `circleLpPow_dirichletKernelPlus_le`.
* `\label{Dn+Hp}`, `\label{sdvukhstoron}`: `circleLpQuasinorm_dirichletKernelPlus_le`,
  `le_circleLpQuasinorm_dirichletKernelPlus`, `circleLpQuasinorm_dirichletKernelPlus_bounds`,
  `circleLpQuasinorm_dirichletKernelPlus_one_bounds`.
* Section 6 dyadic comparison (after `\label{D+Pk-}`):
  `exists_const_dirichletKernelPlus_dyadic_le`, `exists_const_dirichletKernelPlus_natLog_le`.

## Formalization notes

None (in the proof of Theorem 5.1, the step $(\log n)^{1/p} \ge \log n$ requires $n \ge 3$; the
cases $n = 1, 2$ follow directly from $\|D_n^+\|_{H^p} \ge 1$).
-/

namespace Papers.arxiv_2402_08045

public section

noncomputable section

open Complex MeasureTheory Set Filter
open scoped Real Topology

/-! ### Unit-disc Hardy $H^p(\mathbb{D})$ bridge for $D_n^+$ -/

/-- The analytic Dirichlet kernel $D_n^+(w) = \sum_{j=0}^{n-1} w^j$ on $\mathbb{C}$. -/
def diskDirichletKernelPlus (n : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, w ^ j

/-- Definitional unfolding of `diskDirichletKernelPlus`. -/
theorem diskDirichletKernelPlus_def (n : ℕ) :
    diskDirichletKernelPlus n = fun w ↦ ∑ j ∈ Finset.range n, w ^ j := by
  ext w; rw [diskDirichletKernelPlus]

/-- Evaluation formula for `diskDirichletKernelPlus`. -/
@[simp]
theorem diskDirichletKernelPlus_apply (n : ℕ) (w : ℂ) :
    diskDirichletKernelPlus n w = ∑ j ∈ Finset.range n, w ^ j := by
  rw [diskDirichletKernelPlus]

private def dirichletKernelPlusCoeff (n : ℕ) : ℤ →₀ ℂ :=
  (Finset.range n).sum fun j ↦ Finsupp.single (j : ℤ) 1

private lemma dirichletKernelPlusCoeff_apply (n : ℕ) (k : ℤ) :
    dirichletKernelPlusCoeff n k = ∑ j ∈ Finset.range n, if (j : ℤ) = k then (1 : ℂ) else 0 := by
  simp [dirichletKernelPlusCoeff, Finset.sum_apply', Finsupp.single_apply]

private lemma dirichletKernelPlusCoeff_support_nonneg (n : ℕ) :
    ∀ k ∈ (dirichletKernelPlusCoeff n).support, 0 ≤ k := by
  intro k hk
  rw [Finsupp.mem_support_iff, dirichletKernelPlusCoeff_apply] at hk
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  split_ifs at hj with h
  · omega
  · exact absurd rfl hj

private lemma dirichletKernelPlusCoeff_support_Icc (n : ℕ) :
    ∀ k ∈ (dirichletKernelPlusCoeff n).support, k ∈ Set.Icc (0 : ℤ) ((n : ℤ) - 1) := by
  intro k hk
  rw [Finsupp.mem_support_iff, dirichletKernelPlusCoeff_apply] at hk
  obtain ⟨j, hjmem, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  rw [Finset.mem_range] at hjmem
  split_ifs at hj with h
  · exact ⟨by omega, by omega⟩
  · exact absurd rfl hj

private lemma trigPoly_dirichletKernelPlusCoeff (n : ℕ) :
    trigPoly (dirichletKernelPlusCoeff n) = dirichletKernelPlus n := by
  ext z
  have hsum : ∀ s : Finset ℕ,
      trigPoly (s.sum fun j ↦ Finsupp.single (j : ℤ) (1 : ℂ)) z =
        ∑ j ∈ s, fourier (j : ℤ) z := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih, trigPoly_apply,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        trigPoly_apply]
      simp
  simpa [dirichletKernelPlusCoeff, dirichletKernelPlus_apply] using hsum (Finset.range n)

private lemma diskTrigPoly_dirichletKernelPlusCoeff (n : ℕ) :
    diskTrigPoly (dirichletKernelPlusCoeff n) = diskDirichletKernelPlus n := by
  ext w
  have hsum : ∀ s : Finset ℕ,
      diskTrigPoly (s.sum fun j ↦ Finsupp.single (j : ℤ) (1 : ℂ)) w =
        ∑ j ∈ s, w ^ j := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih, diskTrigPoly_apply,
        Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _),
        diskTrigPoly_apply]
      simp
  simpa [dirichletKernelPlusCoeff, diskDirichletKernelPlus_apply] using hsum (Finset.range n)

private lemma continuous_dirichletKernelPlus (n : ℕ) : Continuous (dirichletKernelPlus n) := by
  rw [← trigPoly_dirichletKernelPlusCoeff]
  exact continuous_trigPoly (dirichletKernelPlusCoeff n)

private lemma integrable_norm_dirichletKernelPlus (n : ℕ) :
    Integrable (fun t : UnitAddCircle ↦ ‖dirichletKernelPlus n t‖) AddCircle.haarAddCircle :=
  (continuous_dirichletKernelPlus n).norm.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma intervalIntegrable_norm_rpow_dirichletKernelPlus {p : ℝ} (hp : 0 ≤ p) (n : ℕ)
    (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ ↦ ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ^ p) volume a b :=
  ((((continuous_dirichletKernelPlus n).comp (AddCircle.continuous_mk' (1 : ℝ))).norm).rpow_const
    fun _ ↦ Or.inr hp).intervalIntegrable a b

/-- The analytic Dirichlet kernel `diskDirichletKernelPlus n` belongs to the unit-disc Hardy space
`Complex.MemDiskHardySpace` for every `p > 0`. -/
theorem memDiskHardySpace_diskDirichletKernelPlus {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Complex.MemDiskHardySpace (diskDirichletKernelPlus n) p := by
  rw [← diskTrigPoly_dirichletKernelPlusCoeff]
  exact memDiskHardySpace_diskTrigPoly hp (dirichletKernelPlusCoeff n)

/-- On the unit circle (`r = 1`), the circular $L^p$ mean of `diskDirichletKernelPlus n` agrees
identically with `circleLpQuasinorm p (dirichletKernelPlus n)`. -/
theorem diskIntegralMeanLp_one_diskDirichletKernelPlus (p : ℝ) (n : ℕ) :
    Complex.diskIntegralMeanLp p 1 (diskDirichletKernelPlus n) =
      circleLpQuasinorm p (dirichletKernelPlus n) := by
  rw [← diskTrigPoly_dirichletKernelPlusCoeff, ← trigPoly_dirichletKernelPlusCoeff]
  exact diskIntegralMeanLp_one_diskTrigPoly p (dirichletKernelPlusCoeff_support_nonneg n)

private lemma continuous_diskIntegralMeanLp_diskDirichletKernelPlus {p : ℝ} (hp : 0 < p) (n : ℕ) :
    Continuous fun r : ℝ ↦ Complex.diskIntegralMeanLp p r (diskDirichletKernelPlus n) := by
  have hPcont : Continuous (diskDirichletKernelPlus n) := by
    rw [← diskTrigPoly_dirichletKernelPlusCoeff]
    exact continuous_diskTrigPoly (dirichletKernelPlusCoeff n)
  have hfn : Continuous fun x : ℝ × ℝ ↦
      ‖diskDirichletKernelPlus n ((x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I))‖ ^ p := by
    refine (hPcont.comp ?_).norm.rpow_const fun _ ↦ Or.inr hp.le
    exact (Complex.continuous_ofReal.comp continuous_fst).mul
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hint_cont : Continuous fun r : ℝ ↦
      ∫ θ in (0 : ℝ)..(2 * π),
        ‖diskDirichletKernelPlus n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hfn 0 (2 * π)
  have heq : (fun r : ℝ ↦ Complex.diskIntegralMeanLp p r (diskDirichletKernelPlus n)) =
      fun r : ℝ ↦ ((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        ‖diskDirichletKernelPlus n ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ p) ^
          (1 / p) := by
    ext r
    rw [Complex.diskIntegralMeanLp_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [heq]
  exact (continuous_const.mul hint_cont).rpow_const fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le)

/-- The radial supremum of the circular $L^p$ integral means of `diskDirichletKernelPlus n` over
`r ∈ (0, 1)` equals `circleLpQuasinorm p (dirichletKernelPlus n)`. -/
theorem iSup_diskIntegralMeanLp_diskDirichletKernelPlus {p : ℝ} (hp : 0 < p) (n : ℕ) :
    (⨆ r ∈ Set.Ioo (0 : ℝ) 1, Complex.diskIntegralMeanLp p r (diskDirichletKernelPlus n)) =
      circleLpQuasinorm p (dirichletKernelPlus n) := by
  have hle_each : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      Complex.diskIntegralMeanLp p r (diskDirichletKernelPlus n) ≤
        circleLpQuasinorm p (dirichletKernelPlus n) := fun r hr ↦ by
    rw [← diskTrigPoly_dirichletKernelPlusCoeff, ← trigPoly_dirichletKernelPlusCoeff]
    exact diskIntegralMeanLp_diskTrigPoly_le hp hr.1.le hr.2.le
      (dirichletKernelPlusCoeff_support_nonneg n)
  have hle_outer : ∀ r : ℝ,
      (⨆ (_ : r ∈ Set.Ioo (0 : ℝ) 1),
        Complex.diskIntegralMeanLp p r (diskDirichletKernelPlus n)) ≤
        circleLpQuasinorm p (dirichletKernelPlus n) := fun r ↦
    Real.iSup_le (fun hr ↦ hle_each r hr) (circleLpQuasinorm_nonneg p _)
  refine le_antisymm (Real.iSup_le hle_outer (circleLpQuasinorm_nonneg p _)) ?_
  have hbdd : BddAbove (Set.range fun r : ℝ ↦
      ⨆ (_ : r ∈ Set.Ioo (0 : ℝ) 1),
        Complex.diskIntegralMeanLp p r (diskDirichletKernelPlus n)) :=
    ⟨circleLpQuasinorm p (dirichletKernelPlus n), by rintro _ ⟨r, rfl⟩; exact hle_outer r⟩
  rw [← diskIntegralMeanLp_one_diskDirichletKernelPlus p n]
  have htend : Tendsto (fun r : ℝ ↦ Complex.diskIntegralMeanLp p r (diskDirichletKernelPlus n))
      (𝓝[<] (1 : ℝ)) (𝓝 (Complex.diskIntegralMeanLp p 1 (diskDirichletKernelPlus n))) :=
    (continuous_diskIntegralMeanLp_diskDirichletKernelPlus hp n).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  exact le_ciSup_of_le hbdd r (by rw [ciSup_pos hr])

/-! ### Base cases (`p > 0`) -/

/-- Base case $\|D_1^+\|_{H^p} = 1$ for every `p > 0`. -/
theorem circleLpQuasinorm_dirichletKernelPlus_one {p : ℝ} (hp : 0 < p) :
    circleLpQuasinorm p (dirichletKernelPlus 1) = 1 := by
  rw [← diskIntegralMeanLp_one_diskDirichletKernelPlus p 1]
  have h1 : diskDirichletKernelPlus 1 = fun _ ↦ (1 : ℂ) := by
    ext w; simp [diskDirichletKernelPlus_apply]
  rw [h1, Complex.diskIntegralMeanLp_const hp, norm_one]

/-- Lower bound $\|D_n^+\|_{H^p} \ge 1$ for all `p > 0` and `n ≥ 1`. -/
theorem one_le_circleLpQuasinorm_dirichletKernelPlus {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ circleLpQuasinorm p (dirichletKernelPlus n) := by
  have hcoeff := (norm_coeff_le_circleLpQuasinorm hp (c := dirichletKernelPlusCoeff n)
    (m := 0) (n := (n : ℤ) - 1) (by omega) (dirichletKernelPlusCoeff_support_Icc n)).1
  rw [trigPoly_dirichletKernelPlusCoeff] at hcoeff
  have h0 : dirichletKernelPlusCoeff n 0 = 1 := by
    rw [dirichletKernelPlusCoeff_apply, Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; simp [hj0]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  simpa [h0] using hcoeff

/-! ### Pointwise modulus identity and Haar integral reduction -/

private lemma norm_exp_two_pi_mul_I_sub_one (x : ℝ) :
    ‖Complex.exp (2 * π * Complex.I * (x : ℂ)) - 1‖ = 2 * |Real.sin (π * x)| := by
  have hfact : Complex.exp (2 * π * Complex.I * (x : ℂ)) - 1 =
      Complex.exp (((π * x : ℝ) : ℂ) * Complex.I) *
        (2 * (Real.sin (π * x) : ℂ) * Complex.I) := by
    have hdiff : Complex.exp (((π * x : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((π * x : ℝ) : ℂ) * Complex.I)) =
          2 * (Real.sin (π * x) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, show -(((π * x : ℝ) : ℂ) * Complex.I) =
        ((-(π * x) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
    rw [← hdiff, mul_sub, ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    congr 2; push_cast; ring
  rw [hfact, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

private lemma norm_dirichletKernelPlus_eq (n : ℕ) {u : ℝ} (hsin : Real.sin (π * u) ≠ 0) :
    ‖dirichletKernelPlus n (u : UnitAddCircle)‖ =
      |Real.sin (π * (n : ℝ) * u)| / |Real.sin (π * u)| := by
  let w : ℂ := Complex.exp (2 * π * Complex.I * (u : ℂ))
  have hfourier : ∀ j : ℕ, fourier (j : ℤ) (u : UnitAddCircle) = w ^ j := fun j ↦ by
    rw [fourier_coe_apply, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hw1 : w ≠ 1 := by
    intro h
    have hnorm : ‖w - 1‖ = 0 := by rw [h, sub_self, norm_zero]
    rw [norm_exp_two_pi_mul_I_sub_one] at hnorm
    exact hsin (abs_eq_zero.mp (by linarith))
  have hsum : dirichletKernelPlus n (u : UnitAddCircle) = (w ^ n - 1) / (w - 1) := by
    rw [dirichletKernelPlus_apply]; simp_rw [hfourier]; exact geom_sum_eq hw1 n
  have hwn : w ^ n = Complex.exp (2 * π * Complex.I * ((n * u : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hsum, norm_div, hwn, norm_exp_two_pi_mul_I_sub_one, norm_exp_two_pi_mul_I_sub_one,
    mul_div_mul_left _ _ two_ne_zero, mul_assoc]

private lemma norm_dirichletKernelPlus_neg (n : ℕ) (z : UnitAddCircle) :
    ‖dirichletKernelPlus n (-z)‖ = ‖dirichletKernelPlus n z‖ := by
  refine QuotientAddGroup.induction_on z fun u ↦ ?_
  have hconj : dirichletKernelPlus n (-(u : UnitAddCircle)) =
      starRingEnd ℂ (dirichletKernelPlus n (u : UnitAddCircle)) := by
    simp only [dirichletKernelPlus_apply, map_sum, ← QuotientAddGroup.mk_neg]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_ofReal, map_ofNat]
  rw [hconj, Complex.norm_conj]

private lemma circleLpPow_dirichletKernelPlus_eq_two_mul_integral {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    circleLpPow p (dirichletKernelPlus n) =
      2 * ∫ u in (0 : ℝ)..(1 / 2), ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ^ p := by
  let g : ℝ → ℝ := fun u ↦ ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ^ p
  have hg_even : ∀ u : ℝ, g (-u) = g u := fun u ↦ by
    change ‖dirichletKernelPlus n (((-u : ℝ) : UnitAddCircle))‖ ^ p = _
    rw [QuotientAddGroup.mk_neg, norm_dirichletKernelPlus_neg]
  have hpre := UnitAddCircle.intervalIntegral_preimage (-1 / 2 : ℝ)
    (fun z : UnitAddCircle ↦ ‖dirichletKernelPlus n z‖ ^ p)
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [circleLpPow_def, hhaar, ← hpre, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  have hsplit : ∫ u in (-1 / 2 : ℝ)..(1 / 2), g u =
      (∫ u in (-1 / 2 : ℝ)..0, g u) + ∫ u in (0 : ℝ)..(1 / 2), g u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_norm_rpow_dirichletKernelPlus hp n (-1 / 2) 0)
      (intervalIntegrable_norm_rpow_dirichletKernelPlus hp n 0 (1 / 2))).symm
  have hneg : ∫ u in (-1 / 2 : ℝ)..0, g u = ∫ u in (0 : ℝ)..(1 / 2), g u := by
    have hcomp := intervalIntegral.integral_comp_neg g (a := (0 : ℝ)) (b := 1 / 2)
    simp only [neg_zero, hg_even] at hcomp
    rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, ← hcomp]
  exact hsplit.trans (by rw [hneg, two_mul])

private lemma norm_dirichletKernelPlus_le_of_mem_Ioc (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ≤ |Real.sin (π * (n : ℝ) * u)| / (2 * u) := by
  have hu0 : 0 < u := hu.1
  have hpiu_pos : 0 < π * u := mul_pos Real.pi_pos hu0
  have hpiu_le : π * u ≤ π / 2 := by nlinarith [hu.2, Real.pi_pos]
  have hsin_pos : 0 < Real.sin (π * u) :=
    Real.sin_pos_of_pos_of_lt_pi hpiu_pos (by linarith [Real.pi_pos])
  have hjordan : 2 * u ≤ Real.sin (π * u) := by
    have h := Real.mul_le_sin hpiu_pos.le hpiu_le
    have hsimp : 2 / π * (π * u) = 2 * u := by field_simp [Real.pi_ne_zero]
    linarith
  rw [norm_dirichletKernelPlus_eq n hsin_pos.ne', abs_of_pos hsin_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hjordan

private lemma le_norm_dirichletKernelPlus_of_mem_Ioc (n : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    |Real.sin (π * (n : ℝ) * u)| / (π * u) ≤ ‖dirichletKernelPlus n (u : UnitAddCircle)‖ := by
  have hpiu_pos : 0 < π * u := mul_pos Real.pi_pos hu.1
  have hpiu_le : π * u ≤ π / 2 := by nlinarith [hu.2, Real.pi_pos]
  have hsin_pos : 0 < Real.sin (π * u) :=
    Real.sin_pos_of_pos_of_lt_pi hpiu_pos (by linarith [Real.pi_pos])
  rw [norm_dirichletKernelPlus_eq n hsin_pos.ne', abs_of_pos hsin_pos]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hsin_pos (Real.sin_le hpiu_pos.le)

/-! ### Upper bounds and Theorem 5.1 upper estimate -/

/-- Upper bound `\label{1p}`: for `0 < p < 1` and all `n`,
`circleLpPow p (dirichletKernelPlus n) ≤ (1 - p)⁻¹`. -/
theorem circleLpPow_dirichletKernelPlus_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    circleLpPow p (dirichletKernelPlus n) ≤ (1 - p)⁻¹ := by
  rw [circleLpPow_dirichletKernelPlus_eq_two_mul_integral hp0.le n]
  have hint_lhs := intervalIntegrable_norm_rpow_dirichletKernelPlus hp0.le n 0 (1 / 2)
  have hint_rhs : IntervalIntegrable (fun u : ℝ ↦ (2 : ℝ) ^ (-p) * u ^ (-p)) volume 0 (1 / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' (r := -p) (by linarith)).const_mul _
  have hmono : ∫ u in (0 : ℝ)..(1 / 2), ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ^ p ≤
      ∫ u in (0 : ℝ)..(1 / 2), (2 : ℝ) ^ (-p) * u ^ (-p) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hint_lhs hint_rhs fun u hu ↦ ?_
    have hu0 : 0 < u := hu.1
    have hbound : ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ≤ (2 * u)⁻¹ :=
      (norm_dirichletKernelPlus_le_of_mem_Ioc n ⟨hu0, hu.2.le⟩).trans <| by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    calc ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ^ p
        ≤ ((2 * u)⁻¹) ^ p := Real.rpow_le_rpow (norm_nonneg _) hbound hp0.le
      _ = (2 * u) ^ (-p) := by rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      _ = (2 : ℝ) ^ (-p) * u ^ (-p) := Real.mul_rpow (by positivity) hu0.le
  have heval : ∫ u in (0 : ℝ)..(1 / 2), (2 : ℝ) ^ (-p) * u ^ (-p) =
      (2 : ℝ) ^ (-p) * ((1 / 2 : ℝ) ^ (1 - p) / (1 - p)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      show -p + 1 = 1 - p by ring, Real.zero_rpow (by linarith), sub_zero]
  have h2 : 2 * (2 : ℝ) ^ (-p) * (1 / 2 : ℝ) ^ (1 - p) = 1 := by
    calc 2 * (2 : ℝ) ^ (-p) * (1 / 2 : ℝ) ^ (1 - p)
        = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-p) * ((2 : ℝ) ^ (1 - p))⁻¹ := by
          rw [Real.rpow_one, one_div, Real.inv_rpow two_pos.le]
      _ = (2 : ℝ) ^ (1 - p) * ((2 : ℝ) ^ (1 - p))⁻¹ := by
          rw [← Real.rpow_add two_pos, show (1 : ℝ) + -p = 1 - p by ring]
      _ = 1 := mul_inv_cancel₀ (Real.rpow_pos_of_pos two_pos _).ne'
  calc 2 * ∫ u in (0 : ℝ)..(1 / 2), ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ^ p
      ≤ 2 * ∫ u in (0 : ℝ)..(1 / 2), (2 : ℝ) ^ (-p) * u ^ (-p) :=
        mul_le_mul_of_nonneg_left hmono (by norm_num)
    _ = (2 * (2 : ℝ) ^ (-p) * (1 / 2 : ℝ) ^ (1 - p)) / (1 - p) := by rw [heval]; ring
    _ = (1 - p)⁻¹ := by rw [h2, one_div]

private lemma intervalIntegrable_abs_sin_div_rpow {p : ℝ} (hp0 : 0 ≤ p) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ |Real.sin x| ^ p / x ^ p) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ |Real.sin x| ^ p / x ^ p)
      (volume.restrict (Set.Ioc a b)) :=
    ((Real.continuous_sin.abs.measurable.pow_const p).div
      (measurable_id.pow_const p)).aestronglyMeasurable
  refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioc_lt_top.ne)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx_pos : 0 < x := lt_of_le_of_lt ha hx.1
  rw [Real.norm_of_nonneg (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg hx_pos.le _)), div_le_one (Real.rpow_pos_of_pos hx_pos p)]
  exact Real.rpow_le_rpow (abs_nonneg _)
    (by simpa [abs_of_pos hx_pos] using Real.abs_sin_le_abs (x := x)) hp0

/-- The $H^1$ logarithmic upper bound $\|D_n^+\|_{H^1} \le \log(5n)$ for `n ≥ 1`. -/
theorem circleLpQuasinorm_dirichletKernelPlus_one_le {n : ℕ} (hn : 1 ≤ n) :
    circleLpQuasinorm 1 (dirichletKernelPlus n) ≤ Real.log (5 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpin_pos : 0 < π * (n : ℝ) := mul_pos Real.pi_pos hn_pos
  have h1_le : 1 ≤ π * (n : ℝ) / 2 := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    nlinarith [Real.pi_gt_three]
  rw [circleLpQuasinorm_def, div_self one_ne_zero, Real.rpow_one,
    circleLpPow_dirichletKernelPlus_eq_two_mul_integral zero_le_one n]
  have hint_lhs := intervalIntegrable_norm_rpow_dirichletKernelPlus zero_le_one n 0 (1 / 2)
  have hint_sinc : IntervalIntegrable (fun x : ℝ ↦ |Real.sin x| / x) volume 0
      (π * (n : ℝ) / 2) := by
    simpa [Real.rpow_one] using
      intervalIntegrable_abs_sin_div_rpow zero_le_one 0 (π * (n : ℝ) / 2) le_rfl (by positivity)
  have hint_rhs : IntervalIntegrable (fun u : ℝ ↦ |Real.sin (π * (n : ℝ) * u)| / (2 * u))
      volume 0 (1 / 2) := by
    have hcomp := hint_sinc.comp_mul_left (c := π * (n : ℝ))
    rw [zero_div, show π * (n : ℝ) / 2 / (π * (n : ℝ)) = 1 / 2 by field_simp] at hcomp
    refine (hcomp.const_mul (π * (n : ℝ) / 2)).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun u hu ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
    have hu_ne : u ≠ 0 := hu.1.ne'
    field_simp [hpin_pos.ne', hu_ne]
  have hstep1 : 2 * ∫ u in (0 : ℝ)..(1 / 2),
        ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ^ (1 : ℝ) ≤
      2 * ∫ u in (0 : ℝ)..(1 / 2), |Real.sin (π * (n : ℝ) * u)| / (2 * u) := by
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hint_lhs hint_rhs fun u hu ↦ ?_)
      (by norm_num)
    rw [Real.rpow_one]
    exact norm_dirichletKernelPlus_le_of_mem_Ioc n ⟨hu.1, hu.2.le⟩
  have hcov : 2 * ∫ u in (0 : ℝ)..(1 / 2), |Real.sin (π * (n : ℝ) * u)| / (2 * u) =
      ∫ x in (0 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| / x := by
    have hcomp := intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ |Real.sin x| / x)
      hpin_pos.ne' (a := (0 : ℝ)) (b := 1 / 2)
    rw [mul_zero, smul_eq_mul, show π * (n : ℝ) * (1 / 2) = π * (n : ℝ) / 2 by ring] at hcomp
    have hcongr : ∫ u in (0 : ℝ)..(1 / 2), 2 * (|Real.sin (π * (n : ℝ) * u)| / (2 * u)) =
        ∫ u in (0 : ℝ)..(1 / 2), (π * (n : ℝ)) * (|Real.sin (π * (n : ℝ) * u)| /
          (π * (n : ℝ) * u)) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
      have hu_ne : u ≠ 0 := hu.1.ne'
      field_simp [hpin_pos.ne', hu_ne]
    rw [← intervalIntegral.integral_const_mul, hcongr, intervalIntegral.integral_const_mul, hcomp,
      ← mul_assoc, mul_inv_cancel₀ hpin_pos.ne', one_mul]
  have hint01 : IntervalIntegrable (fun x : ℝ ↦ |Real.sin x| / x) volume 0 1 := by
    simpa [Real.rpow_one] using
      intervalIntegrable_abs_sin_div_rpow zero_le_one 0 1 le_rfl zero_le_one
  have hint1b : IntervalIntegrable (fun x : ℝ ↦ |Real.sin x| / x) volume 1 (π * (n : ℝ) / 2) := by
    simpa [Real.rpow_one] using
      intervalIntegrable_abs_sin_div_rpow zero_le_one 1 (π * (n : ℝ) / 2) zero_le_one h1_le
  have hsplit : ∫ x in (0 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| / x =
      (∫ x in (0 : ℝ)..1, |Real.sin x| / x) +
        ∫ x in (1 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| / x :=
    (intervalIntegral.integral_add_adjacent_intervals hint01 hint1b).symm
  have hpart1 : ∫ x in (0 : ℝ)..1, |Real.sin x| / x ≤ 1 := by
    have h1 : ∫ x in (0 : ℝ)..1, |Real.sin x| / x ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hint01 intervalIntegrable_const
        fun x hx ↦ (div_le_one hx.1).mpr
          (by simpa [abs_of_pos hx.1] using Real.abs_sin_le_abs (x := x))
    simpa using h1
  have hpart2 : ∫ x in (1 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| / x ≤
      Real.log (π * (n : ℝ) / 2) := by
    have hint_inv : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 1 (π * (n : ℝ) / 2) :=
      intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
        rw [Set.uIcc_of_le h1_le] at hx; linarith [hx.1]) continuousOn_id
    have h2 : ∫ x in (1 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| / x ≤
        ∫ x in (1 : ℝ)..(π * (n : ℝ) / 2), x⁻¹ :=
      intervalIntegral.integral_mono_on_of_le_Ioo h1_le hint1b hint_inv fun x hx ↦ by
        rw [← one_div]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (by linarith [hx.1])
    have heval : ∫ x in (1 : ℝ)..(π * (n : ℝ) / 2), x⁻¹ = Real.log (π * (n : ℝ) / 2) := by
      rw [integral_inv_of_pos zero_lt_one (by linarith), div_one]
    rwa [heval] at h2
  have hlog : 1 + Real.log (π * (n : ℝ) / 2) ≤ Real.log (5 * (n : ℝ)) := by
    rw [← Real.log_exp 1, ← Real.log_mul (Real.exp_pos 1).ne' (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have hexp_pi : Real.exp 1 * (π / 2) ≤ 5 := by
      nlinarith [Real.exp_one_lt_d9, Real.pi_lt_d2, Real.exp_pos 1, Real.pi_pos]
    calc Real.exp 1 * (π * (n : ℝ) / 2) = Real.exp 1 * (π / 2) * (n : ℝ) := by ring
      _ ≤ 5 * (n : ℝ) := mul_le_mul_of_nonneg_right hexp_pi hn_pos.le
  linarith [hstep1, hcov, hsplit, hpart1, hpart2, hlog]

/-- Monotonicity of `circleLpQuasinorm p f` in `p ∈ (0, 1]` relative to `p = 1` (by Jensen's
inequality on the probability space `AddCircle.haarAddCircle`). -/
theorem circleLpQuasinorm_le_one {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {f : UnitAddCircle → ℂ}
    (hf : Integrable (fun t ↦ ‖f t‖) AddCircle.haarAddCircle) :
    circleLpQuasinorm p f ≤ circleLpQuasinorm 1 f := by
  have h1p : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (1 / p)) := convexOn_rpow h1p
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 / p)) (Set.Ici (0 : ℝ)) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr (one_div_nonneg.mpr hp0.le)
  have hgp_int : Integrable (fun t : UnitAddCircle ↦ ‖f t‖ ^ p) AddCircle.haarAddCircle := by
    refine ((integrable_const (1 : ℝ)).add hf).mono'
      ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
        hf.aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    by_cases ht : ‖f t‖ ≤ 1
    · calc ‖f t‖ ^ p ≤ 1 ^ p := Real.rpow_le_rpow (norm_nonneg _) ht hp0.le
        _ = 1 := Real.one_rpow p
        _ ≤ 1 + ‖f t‖ := le_add_of_nonneg_right (norm_nonneg _)
    · have ht1 : 1 < ‖f t‖ := lt_of_not_ge ht
      calc ‖f t‖ ^ p ≤ ‖f t‖ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1.le hp1
        _ = ‖f t‖ := Real.rpow_one _
        _ ≤ 1 + ‖f t‖ := le_add_of_nonneg_left zero_le_one
  have hcomp_pt : ∀ t : UnitAddCircle, (‖f t‖ ^ p) ^ (1 / p) = ‖f t‖ := fun t ↦ by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hgi : Integrable ((fun x : ℝ ↦ x ^ (1 / p)) ∘ fun t : UnitAddCircle ↦ ‖f t‖ ^ p)
      AddCircle.haarAddCircle :=
    hf.congr (ae_of_all _ fun t ↦ (hcomp_pt t).symm)
  have hjensen := hconv.map_integral_le hcont isClosed_Ici
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) hgp_int hgi
  rw [circleLpQuasinorm_def, circleLpPow_def, circleLpQuasinorm_def, circleLpPow_def,
    div_self one_ne_zero, Real.rpow_one]
  refine hjensen.trans_eq ?_
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Real.rpow_one]
  exact hcomp_pt t

private lemma inv_one_sub_rpow_le_two_mul {p : ℝ} (hp_half : 1 / 2 ≤ p) (hp1 : p < 1) :
    ((1 - p)⁻¹) ^ (1 / p) ≤ 2 * (1 - p)⁻¹ := by
  set x : ℝ := 1 - p
  have hx_pos : 0 < x := by linarith
  have hp_pos : 0 < p := by linarith
  let a : ℝ := (1 / 2) / p
  let b : ℝ := (1 / 2 - x) / p
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := div_nonneg (by linarith) hp_pos.le
  have hab : a + b = 1 := by
    simp only [a, b]; field_simp [hp_pos.ne']; linarith
  have hcomb : a * x + b * 1 = 1 / 2 := by
    simp only [a, b]; field_simp [hp_pos.ne']; linarith
  have hconv := Real.convexOn_mul_log.2 (show x ∈ Set.Ici (0 : ℝ) from hx_pos.le)
    (show (1 : ℝ) ∈ Set.Ici (0 : ℝ) from zero_le_one) ha hb hab
  simp only [smul_eq_mul, hcomb, Real.log_one, mul_zero, add_zero] at hconv
  have hhalf_log : (1 / 2 : ℝ) * Real.log (1 / 2) = -(1 / 2) * Real.log 2 := by
    rw [one_div, Real.log_inv]; ring
  rw [hhalf_log] at hconv
  have hlog_ineq : -x * Real.log x ≤ p * Real.log 2 := by
    have hmul := mul_le_mul_of_nonneg_left hconv (show 0 ≤ 2 * p by positivity)
    have hrhs : 2 * p * (a * (x * Real.log x)) = x * Real.log x := by
      simp only [a]; field_simp [hp_pos.ne']
    linarith
  have hexp_ineq : x ^ (-x / p) ≤ 2 := by
    rw [Real.rpow_def_of_pos hx_pos, ← Real.exp_log two_pos]
    refine Real.exp_le_exp.mpr ?_
    rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ hp_pos]
    linarith
  have hpow_eq : (x⁻¹) ^ (1 / p) = x ^ (-x / p) * x⁻¹ := by
    rw [Real.inv_rpow hx_pos.le, ← Real.rpow_neg hx_pos.le,
      show x⁻¹ = x ^ (-1 : ℝ) by rw [Real.rpow_neg_one], ← Real.rpow_add hx_pos]
    congr 1; field_simp [hp_pos.ne']; linarith
  rw [hpow_eq]
  exact mul_le_mul_of_nonneg_right hexp_ineq (inv_nonneg.mpr hx_pos.le)

/-- **Upper estimate of Theorem 5.1** (`\label{Dn+Hp}`): for `1 / 2 ≤ p < 1` and `n ≥ 1`,
`‖D_n^+‖_{H^p} ≤ min (2 * (1 - p)⁻¹) (log (5 * n))`. -/
theorem circleLpQuasinorm_dirichletKernelPlus_le {p : ℝ} (hp_half : 1 / 2 ≤ p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    circleLpQuasinorm p (dirichletKernelPlus n) ≤
      min (2 * (1 - p)⁻¹) (Real.log (5 * (n : ℝ))) := by
  have hp0 : 0 < p := by linarith
  refine le_min ?_ ?_
  · calc circleLpQuasinorm p (dirichletKernelPlus n)
        = (circleLpPow p (dirichletKernelPlus n)) ^ (1 / p) := circleLpQuasinorm_def p _
      _ ≤ ((1 - p)⁻¹) ^ (1 / p) :=
          Real.rpow_le_rpow (circleLpPow_nonneg p _)
            (circleLpPow_dirichletKernelPlus_le hp0 hp1 n) (one_div_nonneg.mpr hp0.le)
      _ ≤ 2 * (1 - p)⁻¹ := inv_one_sub_rpow_le_two_mul hp_half hp1
  · exact (circleLpQuasinorm_le_one hp0 hp1.le (integrable_norm_dirichletKernelPlus n)).trans
      (circleLpQuasinorm_dirichletKernelPlus_one_le hn)

/-! ### Lower bound and Theorem 5.1 (`\label{Dn+Hp}`, `\label{sdvukhstoron}`) -/

private lemma block_lower_bound {p : ℝ} (hp0 : 0 < p) (k : ℕ) :
    (2 : ℝ) ^ (p / 2 - 2) * π ^ (1 - p) * ((k + 1 : ℕ) : ℝ) ^ (-p) ≤
      ∫ x in (π / 2 * (k : ℝ))..(π / 2 * ((k + 1 : ℕ) : ℝ)), |Real.sin x| ^ p / x ^ p := by
  have hk_nonneg : (0 : ℝ) ≤ π / 2 * (k : ℝ) := by positivity
  have hk_le : π / 2 * (k : ℝ) ≤ π / 2 * ((k + 1 : ℕ) : ℝ) := by
    have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
    nlinarith [Real.pi_pos]
  let a : ℝ := if Even k then π / 2 * (k : ℝ) + π / 4 else π / 2 * (k : ℝ)
  let b : ℝ := a + π / 4
  have ha_ge : π / 2 * (k : ℝ) ≤ a := by simp only [a]; split_ifs <;> linarith [Real.pi_pos]
  have hab : a ≤ b := by simp only [b]; linarith [Real.pi_pos]
  have hb_le : b ≤ π / 2 * ((k + 1 : ℕ) : ℝ) := by
    simp only [b, a, Nat.cast_add, Nat.cast_one]; split_ifs <;> linarith [Real.pi_pos]
  have hsin_ge : ∀ x ∈ Set.Icc a b, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ |Real.sin x| := by
    intro x hx
    have hsqrt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = Real.sin (π / 4) := by
      rw [Real.sin_pi_div_four, Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
      have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
      field_simp [hne]; linarith
    rw [hsqrt]
    by_cases hk : Even k
    · simp only [a, b, hk, ↓reduceIte] at hx
      obtain ⟨q, rfl⟩ := hk
      push_cast at hx
      set y : ℝ := x - (q : ℝ) * π
      have hy1 : π / 4 ≤ y := by linarith [hx.1]
      have hy2 : y ≤ π / 2 := by linarith [hx.2]
      have hx_eq : x = y + (q : ℝ) * π := by ring
      rw [hx_eq, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy2 hy1
    · simp only [a, b, hk, ↓reduceIte] at hx
      obtain ⟨q, rfl⟩ := Nat.not_even_iff_odd.mp hk
      push_cast at hx
      set y : ℝ := ((q + 1 : ℕ) : ℝ) * π - x
      have hy1 : π / 4 ≤ y := by simp only [y, Nat.cast_add, Nat.cast_one]; linarith [hx.2]
      have hy2 : y ≤ π / 2 := by simp only [y, Nat.cast_add, Nat.cast_one]; linarith [hx.1]
      have hx_eq : x = -y + ((q + 1 : ℕ) : ℝ) * π := by ring
      rw [hx_eq, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Real.sin_neg, abs_neg,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos]))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hy2 hy1
  have hint_full : IntervalIntegrable (fun x : ℝ ↦ |Real.sin x| ^ p / x ^ p) volume
      (π / 2 * (k : ℝ)) (π / 2 * ((k + 1 : ℕ) : ℝ)) :=
    intervalIntegrable_abs_sin_div_rpow hp0.le _ _ hk_nonneg hk_le
  have hint_ab : IntervalIntegrable (fun x : ℝ ↦ |Real.sin x| ^ p / x ^ p) volume a b :=
    intervalIntegrable_abs_sin_div_rpow hp0.le a b (hk_nonneg.trans ha_ge) hab
  let c : ℝ := (2 : ℝ) ^ (-p / 2) * (π / 2 * ((k + 1 : ℕ) : ℝ)) ^ (-p)
  have hsub : ∫ x in a..b, |Real.sin x| ^ p / x ^ p ≤
      ∫ x in (π / 2 * (k : ℝ))..(π / 2 * ((k + 1 : ℕ) : ℝ)), |Real.sin x| ^ p / x ^ p := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hk_le]
    refine setIntegral_mono_set
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hk_le).mp hint_full) ?_
      (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc ha_ge hb_le))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg (hk_nonneg.trans hx.1.le) _)
  have hconst_le : ∫ _ in a..b, c ≤ ∫ x in a..b, |Real.sin x| ^ p / x ^ p := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab intervalIntegrable_const hint_ab
      fun x hx ↦ ?_
    have hx_pos : 0 < x := lt_of_le_of_lt (hk_nonneg.trans ha_ge) hx.1
    have hx_le : x ≤ π / 2 * ((k + 1 : ℕ) : ℝ) := hx.2.le.trans hb_le
    have hnum : (2 : ℝ) ^ (-p / 2) ≤ |Real.sin x| ^ p := by
      calc (2 : ℝ) ^ (-p / 2)
          = ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ p := by rw [← Real.rpow_mul two_pos.le]; congr 1; ring
        _ ≤ |Real.sin x| ^ p :=
            Real.rpow_le_rpow (Real.rpow_nonneg two_pos.le _)
              (hsin_ge x ⟨hx.1.le, hx.2.le⟩) hp0.le
    have hden : (π / 2 * ((k + 1 : ℕ) : ℝ)) ^ (-p) ≤ (x ^ p)⁻¹ := by
      rw [Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx_pos p)
        (Real.rpow_le_rpow hx_pos.le hx_le hp0.le)
    calc c = (2 : ℝ) ^ (-p / 2) * (π / 2 * ((k + 1 : ℕ) : ℝ)) ^ (-p) := rfl
      _ ≤ |Real.sin x| ^ p * (x ^ p)⁻¹ :=
          mul_le_mul hnum hden (Real.rpow_nonneg (by positivity) _)
            (Real.rpow_nonneg (abs_nonneg _) _)
      _ = |Real.sin x| ^ p / x ^ p := (div_eq_mul_inv _ _).symm
  have heval : ∫ _ in a..b, c = (2 : ℝ) ^ (p / 2 - 2) * π ^ (1 - p) * ((k + 1 : ℕ) : ℝ) ^ (-p) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = π / 4 by simp only [b]; ring]
    simp only [c]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow Real.pi_pos.le two_pos.le]
    have h2pow : (4 : ℝ)⁻¹ * (2 : ℝ) ^ (-p / 2) * ((2 : ℝ) ^ (-p))⁻¹ = (2 : ℝ) ^ (p / 2 - 2) := by
      rw [show (4 : ℝ)⁻¹ = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
        ← Real.rpow_neg two_pos.le, neg_neg, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1; ring
    have hpipow : π * π ^ (-p) = π ^ (1 - p) := by
      calc π * π ^ (-p) = π ^ (1 : ℝ) * π ^ (-p) := by rw [Real.rpow_one]
        _ = π ^ (1 - p) := by rw [← Real.rpow_add Real.pi_pos]; congr 1
    calc π / 4 * ((2 : ℝ) ^ (-p / 2) * (π ^ (-p) / (2 : ℝ) ^ (-p) * ((k + 1 : ℕ) : ℝ) ^ (-p)))
        = ((4 : ℝ)⁻¹ * (2 : ℝ) ^ (-p / 2) * ((2 : ℝ) ^ (-p))⁻¹) * (π * π ^ (-p)) *
            ((k + 1 : ℕ) : ℝ) ^ (-p) := by ring
      _ = (2 : ℝ) ^ (p / 2 - 2) * π ^ (1 - p) * ((k + 1 : ℕ) : ℝ) ^ (-p) := by
          rw [h2pow, hpipow]
  exact heval ▸ (hconst_le.trans hsub)

/-- Power-form lower bound (Section 5): for `0 < p < 1` and `n ≥ 1`,
`2 ^ (p / 2 - 1) * (1 - n ^ (p - 1)) / (π ^ p * (1 - p)) ≤ circleLpPow p (dirichletKernelPlus n)`.
-/
theorem le_circleLpPow_dirichletKernelPlus {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    (2 : ℝ) ^ (p / 2 - 1) * (1 - (n : ℝ) ^ (p - 1)) / (π ^ p * (1 - p)) ≤
      circleLpPow p (dirichletKernelPlus n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpin_pos : 0 < π * (n : ℝ) := mul_pos Real.pi_pos hn_pos
  rw [circleLpPow_dirichletKernelPlus_eq_two_mul_integral hp0.le n]
  have hint_rhs := intervalIntegrable_norm_rpow_dirichletKernelPlus hp0.le n 0 (1 / 2)
  have hint_x : IntervalIntegrable (fun x : ℝ ↦ |Real.sin x| ^ p / x ^ p) volume 0
      (π * (n : ℝ) / 2) :=
    intervalIntegrable_abs_sin_div_rpow hp0.le 0 (π * (n : ℝ) / 2) le_rfl (by positivity)
  have hpt_eq : ∀ u : ℝ, 0 < u →
      (n : ℝ) ^ p * (|Real.sin (π * (n : ℝ) * u)| ^ p / (π * (n : ℝ) * u) ^ p) =
        (|Real.sin (π * (n : ℝ) * u)| / (π * u)) ^ p := fun u hu ↦ by
    rw [Real.div_rpow (abs_nonneg _) (by positivity),
      Real.mul_rpow hpin_pos.le hu.le, Real.mul_rpow Real.pi_pos.le hn_pos.le,
      Real.mul_rpow Real.pi_pos.le hu.le]
    field_simp [(Real.rpow_pos_of_pos hn_pos p).ne', (Real.rpow_pos_of_pos Real.pi_pos p).ne',
      (Real.rpow_pos_of_pos hu p).ne']
  have hint_lhs : IntervalIntegrable
      (fun u : ℝ ↦ (|Real.sin (π * (n : ℝ) * u)| / (π * u)) ^ p) volume 0 (1 / 2) := by
    have hcomp := hint_x.comp_mul_left (c := π * (n : ℝ))
    rw [zero_div, show π * (n : ℝ) / 2 / (π * (n : ℝ)) = 1 / 2 by field_simp] at hcomp
    refine (hcomp.const_mul ((n : ℝ) ^ p)).congr_ae
      (ae_restrict_of_forall_mem measurableSet_uIoc fun u hu ↦ ?_)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
    exact hpt_eq u hu.1
  have hstep1 : 2 * ∫ u in (0 : ℝ)..(1 / 2), (|Real.sin (π * (n : ℝ) * u)| / (π * u)) ^ p ≤
      2 * ∫ u in (0 : ℝ)..(1 / 2), ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ^ p := by
    refine mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num) hint_lhs hint_rhs fun u hu ↦ ?_)
      (by norm_num)
    have hu0 : 0 < u := hu.1
    exact Real.rpow_le_rpow (by positivity)
      (le_norm_dirichletKernelPlus_of_mem_Ioc n ⟨hu0, hu.2.le⟩) hp0.le
  have hcov : 2 * ∫ u in (0 : ℝ)..(1 / 2), (|Real.sin (π * (n : ℝ) * u)| / (π * u)) ^ p =
      2 * (n : ℝ) ^ (p - 1) / π *
        ∫ x in (0 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| ^ p / x ^ p := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun x : ℝ ↦ |Real.sin x| ^ p / x ^ p) hpin_pos.ne' (a := (0 : ℝ)) (b := 1 / 2)
    rw [mul_zero, smul_eq_mul, show π * (n : ℝ) * (1 / 2) = π * (n : ℝ) / 2 by ring] at hcomp
    have hcongr : ∫ u in (0 : ℝ)..(1 / 2), (|Real.sin (π * (n : ℝ) * u)| / (π * u)) ^ p =
        ∫ u in (0 : ℝ)..(1 / 2),
          (n : ℝ) ^ p * (|Real.sin (π * (n : ℝ) * u)| ^ p / (π * (n : ℝ) * u) ^ p) :=
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hu
        exact (hpt_eq u hu.1).symm)
    rw [hcongr, intervalIntegral.integral_const_mul, hcomp]
    have hnp : (n : ℝ) ^ p * (n : ℝ)⁻¹ = (n : ℝ) ^ (p - 1) := by
      rw [Real.rpow_sub hn_pos, Real.rpow_one, div_eq_mul_inv]
    calc 2 * ((n : ℝ) ^ p * ((π * (n : ℝ))⁻¹ *
            ∫ x in (0 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| ^ p / x ^ p))
        = 2 * ((n : ℝ) ^ p * (n : ℝ)⁻¹) / π *
            ∫ x in (0 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| ^ p / x ^ p := by rw [mul_inv]; ring
      _ = 2 * (n : ℝ) ^ (p - 1) / π *
            ∫ x in (0 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| ^ p / x ^ p := by rw [hnp]
  have hsum_eq : ∑ k ∈ Finset.range n,
      ∫ x in (π / 2 * (k : ℝ))..(π / 2 * ((k + 1 : ℕ) : ℝ)), |Real.sin x| ^ p / x ^ p =
      ∫ x in (0 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| ^ p / x ^ p := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun x : ℝ ↦ |Real.sin x| ^ p / x ^ p) (a := fun k : ℕ ↦ π / 2 * (k : ℝ))
      (n := n) (fun k _ ↦ intervalIntegrable_abs_sin_div_rpow hp0.le _ _ (by positivity) (by
        have : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        nlinarith [Real.pi_pos]))
    simpa [mul_zero, div_mul_eq_mul_div] using h
  have hblocks : (2 : ℝ) ^ (p / 2 - 2) * π ^ (1 - p) *
        ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-p) ≤
      ∫ x in (0 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| ^ p / x ^ p := by
    rw [← hsum_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ ↦ block_lower_bound hp0 k
  have hsum_int : (((n + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p) ≤
      ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-p) := by
    have hterm : ∀ k : ℕ,
        ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 1 + 1 : ℕ) : ℝ), t ^ (-p) ≤ ((k + 1 : ℕ) : ℝ) ^ (-p) := by
      intro k
      have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (k + 1)
      have hmono : ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 1 + 1 : ℕ) : ℝ), t ^ (-p) ≤
          ∫ _ in ((k + 1 : ℕ) : ℝ)..((k + 1 + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-p) :=
        intervalIntegral.integral_mono_on_of_le_Ioo hle
          (intervalIntegral.intervalIntegrable_rpow' (r := -p) (by linarith))
          intervalIntegrable_const fun t ht ↦ by
            rw [Real.rpow_neg (hk1.trans ht.1).le, Real.rpow_neg hk1.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hk1 p)
              (Real.rpow_le_rpow hk1.le ht.1.le hp0.le)
      have hconst : ∫ _ in ((k + 1 : ℕ) : ℝ)..((k + 1 + 1 : ℕ) : ℝ), ((k + 1 : ℕ) : ℝ) ^ (-p) =
          ((k + 1 : ℕ) : ℝ) ^ (-p) := by
        rw [intervalIntegral.integral_const, smul_eq_mul,
          show ((k + 1 + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul]
      exact hmono.trans_eq hconst
    have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t : ℝ ↦ t ^ (-p)) (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (n := n)
      (fun k _ ↦ intervalIntegral.intervalIntegrable_rpow' (r := -p) (by linarith))
    have heval : ∫ t in (1 : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-p) =
        (((n + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p) := by
      rw [integral_rpow (Or.inl (by linarith)), show -p + 1 = 1 - p by ring, Real.one_rpow]
    calc (((n + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p)
        = ∫ t in (1 : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (-p) := heval.symm
      _ = ∑ k ∈ Finset.range n,
            ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 1 + 1 : ℕ) : ℝ), t ^ (-p) := by
          simpa using hsum_adj.symm
      _ ≤ ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-p) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
  have hfinal_num : 1 - (n : ℝ) ^ (p - 1) ≤
      (n : ℝ) ^ (p - 1) * (((n + 1 : ℕ) : ℝ) ^ (1 - p) - 1) := by
    have hle_n : (n : ℝ) ^ (1 - p) ≤ ((n + 1 : ℕ) : ℝ) ^ (1 - p) :=
      Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by linarith)
    have hprod : 1 ≤ (n : ℝ) ^ (p - 1) * ((n + 1 : ℕ) : ℝ) ^ (1 - p) := by
      calc (1 : ℝ) = (n : ℝ) ^ (p - 1) * (n : ℝ) ^ (1 - p) := by
            rw [← Real.rpow_add hn_pos, show (p - 1) + (1 - p) = 0 by ring, Real.rpow_zero]
        _ ≤ (n : ℝ) ^ (p - 1) * ((n + 1 : ℕ) : ℝ) ^ (1 - p) :=
            mul_le_mul_of_nonneg_left hle_n (Real.rpow_nonneg hn_pos.le _)
    linarith
  have hconst_simp : 2 * (n : ℝ) ^ (p - 1) / π * ((2 : ℝ) ^ (p / 2 - 2) * π ^ (1 - p)) =
      (2 : ℝ) ^ (p / 2 - 1) / π ^ p * (n : ℝ) ^ (p - 1) := by
    have h2 : 2 * (2 : ℝ) ^ (p / 2 - 2) = (2 : ℝ) ^ (p / 2 - 1) := by
      calc 2 * (2 : ℝ) ^ (p / 2 - 2) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p / 2 - 2) := by
            rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (p / 2 - 1) := by rw [← Real.rpow_add two_pos]; congr 1; ring
    have hpi : π ^ (1 - p) / π = (π ^ p)⁻¹ := by
      rw [Real.rpow_sub Real.pi_pos, Real.rpow_one, div_div, mul_comm, ← div_div,
        div_self Real.pi_ne_zero, one_div]
    calc 2 * (n : ℝ) ^ (p - 1) / π * ((2 : ℝ) ^ (p / 2 - 2) * π ^ (1 - p))
        = (2 * (2 : ℝ) ^ (p / 2 - 2)) * (π ^ (1 - p) / π) * (n : ℝ) ^ (p - 1) := by ring
      _ = (2 : ℝ) ^ (p / 2 - 1) / π ^ p * (n : ℝ) ^ (p - 1) := by
          rw [h2, hpi, ← div_eq_mul_inv]
  calc (2 : ℝ) ^ (p / 2 - 1) * (1 - (n : ℝ) ^ (p - 1)) / (π ^ p * (1 - p))
      = (2 : ℝ) ^ (p / 2 - 1) / π ^ p * ((1 - (n : ℝ) ^ (p - 1)) / (1 - p)) := by
          rw [mul_div_mul_comm]
    _ ≤ (2 : ℝ) ^ (p / 2 - 1) / π ^ p *
          ((n : ℝ) ^ (p - 1) * ((((n + 1 : ℕ) : ℝ) ^ (1 - p) - 1) / (1 - p))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hfinal_num (by linarith)
    _ ≤ (2 : ℝ) ^ (p / 2 - 1) / π ^ p *
          ((n : ℝ) ^ (p - 1) * ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-p)) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_int (Real.rpow_nonneg hn_pos.le _)) (by positivity)
    _ = 2 * (n : ℝ) ^ (p - 1) / π *
          ((2 : ℝ) ^ (p / 2 - 2) * π ^ (1 - p) *
            ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ) ^ (-p)) := by
        rw [← mul_assoc, ← hconst_simp]; ring
    _ ≤ 2 * (n : ℝ) ^ (p - 1) / π *
          ∫ x in (0 : ℝ)..(π * (n : ℝ) / 2), |Real.sin x| ^ p / x ^ p :=
        mul_le_mul_of_nonneg_left hblocks (by positivity)
    _ = 2 * ∫ u in (0 : ℝ)..(1 / 2), (|Real.sin (π * (n : ℝ) * u)| / (π * u)) ^ p := hcov.symm
    _ ≤ 2 * ∫ u in (0 : ℝ)..(1 / 2), ‖dirichletKernelPlus n (u : UnitAddCircle)‖ ^ p := hstep1

private lemma one_sub_exp_neg_one_pos : 0 < 1 - Real.exp (-1) := by
  have : Real.exp (-1) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
  rw [Real.exp_zero] at this; linarith

private lemma one_sub_exp_neg_ge_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - Real.exp (-1)) * u ≤ 1 - Real.exp (-u) := by
  have hconv := convexOn_exp.2 (mem_univ (-1 : ℝ)) (mem_univ (0 : ℝ)) hu0 (by linarith : 0 ≤ 1 - u)
    (by ring : u + (1 - u) = 1)
  simp only [smul_eq_mul, mul_neg, mul_one, mul_zero, add_zero, Real.exp_zero] at hconv
  linarith

private lemma lower_const_factor_le {p : ℝ} (hp_half : 1 / 2 ≤ p) (hp1 : p < 1) :
    Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) ≤
      (2 : ℝ) ^ (1 / 2 - 1 / p) * (1 - Real.exp (-1)) ^ (1 / p) / π := by
  have hp0 : 0 < p := by linarith
  have h1p_le2 : 1 / p ≤ 2 := by rw [div_le_iff₀ hp0]; linarith
  have hexp_pos : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have hexp_le1 : 1 - Real.exp (-1) ≤ 1 := by linarith [Real.exp_pos (-1)]
  have h2pow : Real.sqrt 2 / 4 ≤ (2 : ℝ) ^ (1 / 2 - 1 / p) := by
    have hsqrt : Real.sqrt 2 / 4 = (2 : ℝ) ^ (1 / 2 - 2 : ℝ) := by
      rw [Real.rpow_sub two_pos, Real.sqrt_eq_rpow]; norm_num
    rw [hsqrt]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hepow : (1 - Real.exp (-1)) ^ 2 ≤ (1 - Real.exp (-1)) ^ (1 / p) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hexp_pos hexp_le1 (by norm_cast)
  calc Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π)
      = (Real.sqrt 2 / 4) * (1 - Real.exp (-1)) ^ 2 / π := by ring
    _ ≤ (2 : ℝ) ^ (1 / 2 - 1 / p) * (1 - Real.exp (-1)) ^ (1 / p) / π :=
        div_le_div_of_nonneg_right
          (mul_le_mul h2pow hepow (sq_nonneg _) (Real.rpow_nonneg two_pos.le _)) Real.pi_pos.le

/-- **Lower estimate of Theorem 5.1** (`\label{Dn+Hp}`): for `1 / 2 ≤ p < 1` and `n ≥ 1`,
`√2 (1 - e⁻¹)² / (4π) * min ((1 - p)⁻¹) (log n) ≤ ‖D_n^+‖_{H^p}`. -/
theorem le_circleLpQuasinorm_dirichletKernelPlus {p : ℝ} (hp_half : 1 / 2 ≤ p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) *
        min ((1 - p)⁻¹) (Real.log (n : ℝ)) ≤
      circleLpQuasinorm p (dirichletKernelPlus n) := by
  have hp0 : 0 < p := by linarith
  have h1p_ge1 : 1 ≤ 1 / p := (one_le_div hp0).mpr hp1.le
  have hexp_pos : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have hc0_pos : 0 < Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) := by positivity
  by_cases hn1 : n = 1
  · subst hn1
    have hmin : min ((1 - p)⁻¹) (Real.log ((1 : ℕ) : ℝ)) = 0 := by
      simp only [Nat.cast_one, Real.log_one]
      exact min_eq_right (inv_nonneg.mpr (by linarith))
    rw [hmin, mul_zero]
    exact circleLpQuasinorm_nonneg p _
  · by_cases hn2 : n = 2
    · subst hn2
      have hlog2 : Real.log ((2 : ℕ) : ℝ) < 1 := by
        simpa using Real.log_two_lt_d9.trans (by norm_num)
      have hc0_lt1 : Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) < 1 := by
        have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have he1 : (1 - Real.exp (-1)) ^ 2 < 1 := by
          have : 1 - Real.exp (-1) < 1 := by linarith [Real.exp_pos (-1)]
          nlinarith
        rw [div_lt_one (by positivity)]; nlinarith [Real.pi_gt_three]
      calc Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) *
              min ((1 - p)⁻¹) (Real.log ((2 : ℕ) : ℝ))
          ≤ Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) * Real.log ((2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hc0_pos.le
        _ ≤ Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) * 1 :=
            mul_le_mul_of_nonneg_left hlog2.le hc0_pos.le
        _ ≤ 1 := by linarith
        _ ≤ circleLpQuasinorm p (dirichletKernelPlus 2) :=
            one_le_circleLpQuasinorm_dirichletKernelPlus hp0 (by omega)
    · have hn3 : 3 ≤ n := by omega
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
        rw [← Real.log_exp 1]
        refine Real.log_le_log (Real.exp_pos 1) ?_
        have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
        linarith [Real.exp_one_lt_d9]
      have hpow_lb : (2 : ℝ) ^ (p / 2 - 1) * ((1 - (n : ℝ) ^ (p - 1)) / (1 - p)) / π ^ p ≤
          circleLpPow p (dirichletKernelPlus n) := by
        refine le_trans (le_of_eq ?_) (le_circleLpPow_dirichletKernelPlus hp0 hp1 hn)
        rw [mul_div_assoc, div_div, mul_comm (1 - p), ← mul_div_assoc]
      have hnp_eq : (n : ℝ) ^ (p - 1) = Real.exp (-((1 - p) * Real.log (n : ℝ))) := by
        rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring
      have hrpow_base : ∀ X : ℝ, 0 ≤ X →
          ((2 : ℝ) ^ (p / 2 - 1) * X / π ^ p) ^ (1 / p) =
            (2 : ℝ) ^ (1 / 2 - 1 / p) * X ^ (1 / p) / π := fun X hX ↦ by
        rw [Real.div_rpow (mul_nonneg (Real.rpow_nonneg two_pos.le _) hX)
            (Real.rpow_nonneg Real.pi_pos.le _),
          Real.mul_rpow (Real.rpow_nonneg two_pos.le _) hX,
          ← Real.rpow_mul two_pos.le, ← Real.rpow_mul Real.pi_pos.le,
          mul_one_div_cancel hp0.ne', Real.rpow_one]
        congr 2; field_simp [hp0.ne']
      by_cases hcase : 1 ≤ (1 - p) * Real.log (n : ℝ)
      · have hmin : min ((1 - p)⁻¹) (Real.log (n : ℝ)) = (1 - p)⁻¹ :=
          min_eq_left ((inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith))
        rw [hmin]
        have hexp_le : 1 - Real.exp (-1) ≤ 1 - (n : ℝ) ^ (p - 1) := by
          rw [hnp_eq]
          linarith [Real.exp_le_exp.mpr (show -((1 - p) * Real.log (n : ℝ)) ≤ -1 by linarith)]
        have h1 : (2 : ℝ) ^ (p / 2 - 1) * ((1 - Real.exp (-1)) * (1 - p)⁻¹) / π ^ p ≤
            circleLpPow p (dirichletKernelPlus n) := by
          refine le_trans ?_ hpow_lb
          rw [div_eq_mul_inv (1 - (n : ℝ) ^ (p - 1))]
          gcongr
        have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr hp0.le)
        rw [← circleLpQuasinorm_def, hrpow_base _ (by positivity),
          Real.mul_rpow hexp_pos.le (inv_nonneg.mpr (by linarith))] at h2
        have hinv_ge1 : 1 ≤ (1 - p)⁻¹ := (one_le_inv₀ (by linarith)).mpr (by linarith)
        have hinv_rpow : (1 - p)⁻¹ ≤ ((1 - p)⁻¹) ^ (1 / p) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hinv_ge1 h1p_ge1
        calc Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) * (1 - p)⁻¹
            ≤ ((2 : ℝ) ^ (1 / 2 - 1 / p) * (1 - Real.exp (-1)) ^ (1 / p) / π) *
                ((1 - p)⁻¹) ^ (1 / p) :=
              mul_le_mul (lower_const_factor_le hp_half hp1) hinv_rpow
                (inv_nonneg.mpr (by linarith)) (by positivity)
          _ = (2 : ℝ) ^ (1 / 2 - 1 / p) *
                ((1 - Real.exp (-1)) ^ (1 / p) * ((1 - p)⁻¹) ^ (1 / p)) / π := by ring
          _ ≤ circleLpQuasinorm p (dirichletKernelPlus n) := h2
      · have hcase_lt : (1 - p) * Real.log (n : ℝ) < 1 := lt_of_not_ge hcase
        have hmin : min ((1 - p)⁻¹) (Real.log (n : ℝ)) = Real.log (n : ℝ) := by
          refine min_eq_right ?_
          rw [← one_div, le_div_iff₀ (by linarith)]
          linarith
        rw [hmin]
        have hconv := one_sub_exp_neg_ge_of_mem_Icc
          (mul_nonneg (by linarith) (by linarith : 0 ≤ Real.log (n : ℝ))) hcase_lt.le
        have hdiv : (1 - Real.exp (-1)) * Real.log (n : ℝ) ≤
            (1 - (n : ℝ) ^ (p - 1)) / (1 - p) := by
          rw [hnp_eq, le_div_iff₀ (by linarith)]; linarith
        have h1 : (2 : ℝ) ^ (p / 2 - 1) * ((1 - Real.exp (-1)) * Real.log (n : ℝ)) / π ^ p ≤
            circleLpPow p (dirichletKernelPlus n) :=
          le_trans (by gcongr) hpow_lb
        have h2 := Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr hp0.le)
        rw [← circleLpQuasinorm_def, hrpow_base _ (by positivity),
          Real.mul_rpow hexp_pos.le (by linarith)] at h2
        have hlog_rpow : Real.log (n : ℝ) ≤ (Real.log (n : ℝ)) ^ (1 / p) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hlog_ge1 h1p_ge1
        calc Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) * Real.log (n : ℝ)
            ≤ ((2 : ℝ) ^ (1 / 2 - 1 / p) * (1 - Real.exp (-1)) ^ (1 / p) / π) *
                (Real.log (n : ℝ)) ^ (1 / p) :=
              mul_le_mul (lower_const_factor_le hp_half hp1) hlog_rpow
                (by linarith) (by positivity)
          _ = (2 : ℝ) ^ (1 / 2 - 1 / p) *
                ((1 - Real.exp (-1)) ^ (1 / p) * (Real.log (n : ℝ)) ^ (1 / p)) / π := by ring
          _ ≤ circleLpQuasinorm p (dirichletKernelPlus n) := h2

/-- **Theorem 5.1** (`\label{Dn+Hp}`, `\label{sdvukhstoron}`): for `1 / 2 ≤ p < 1` and `n ≥ 1`,
$$\frac{\sqrt{2}(1 - e^{-1})^2}{4\pi} \min\{(1 - p)^{-1}, \log n\} \le \|D_n^+\|_{H^p} \le
  \min\{2(1 - p)^{-1}, \log(5n)\}.$$ -/
theorem circleLpQuasinorm_dirichletKernelPlus_bounds {p : ℝ} (hp_half : 1 / 2 ≤ p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) *
        min ((1 - p)⁻¹) (Real.log (n : ℝ)) ≤
      circleLpQuasinorm p (dirichletKernelPlus n) ∧
    circleLpQuasinorm p (dirichletKernelPlus n) ≤
      min (2 * (1 - p)⁻¹) (Real.log (5 * (n : ℝ))) :=
  ⟨le_circleLpQuasinorm_dirichletKernelPlus hp_half hp1 hn,
    circleLpQuasinorm_dirichletKernelPlus_le hp_half hp1 hn⟩

/-- Two-sided $H^1$ bounds for the analytic Dirichlet kernel (`p = 1` counterpart of Theorem 5.1):
for `n ≥ 1`,
`√2 (1 - e⁻¹)² / (4π) * log n ≤ ‖D_n^+‖_{H^1} ≤ log (5n)`. -/
theorem circleLpQuasinorm_dirichletKernelPlus_one_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) * Real.log (n : ℝ) ≤
      circleLpQuasinorm 1 (dirichletKernelPlus n) ∧
    circleLpQuasinorm 1 (dirichletKernelPlus n) ≤ Real.log (5 * (n : ℝ)) := by
  refine ⟨?_, circleLpQuasinorm_dirichletKernelPlus_one_le hn⟩
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  let p : ℝ := max (1 / 2) (1 - (Real.log (n : ℝ) + 1)⁻¹)
  have hp_half : 1 / 2 ≤ p := le_max_left _ _
  have hp1 : p < 1 :=
    max_lt (by norm_num) (by linarith [inv_pos.mpr (by linarith : 0 < Real.log (n : ℝ) + 1)])
  have hp0 : 0 < p := by linarith
  have hmin : min ((1 - p)⁻¹) (Real.log (n : ℝ)) = Real.log (n : ℝ) := by
    refine min_eq_right ?_
    have h1p : 1 - p ≤ (Real.log (n : ℝ) + 1)⁻¹ := by
      have : 1 - (Real.log (n : ℝ) + 1)⁻¹ ≤ p := le_max_right _ _
      linarith
    have hinv : Real.log (n : ℝ) + 1 ≤ (1 - p)⁻¹ := by
      rw [← inv_inv (Real.log (n : ℝ) + 1)]
      exact inv_anti₀ (by linarith) h1p
    linarith
  calc Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) * Real.log (n : ℝ)
      = Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π) *
          min ((1 - p)⁻¹) (Real.log (n : ℝ)) := by rw [hmin]
    _ ≤ circleLpQuasinorm p (dirichletKernelPlus n) :=
        le_circleLpQuasinorm_dirichletKernelPlus hp_half hp1 hn
    _ ≤ circleLpQuasinorm 1 (dirichletKernelPlus n) :=
        circleLpQuasinorm_le_one hp0 hp1.le (integrable_norm_dirichletKernelPlus n)

/-! ### Dyadic comparison estimates for Section 6 -/

/-- Uniform dyadic comparison estimate for `n ≥ 4`: there is an explicit constant `c > 0`
independent of `p ∈ [1/2, 1)` and `n ≥ 4` such that
`c * ‖D_n^+‖_{H^p} ≤ ‖D_{2^{⌊log₂ n⌋ - 1} - 1}^+‖_{H^p}`. -/
theorem exists_const_dirichletKernelPlus_natLog_le :
    ∃ c > 0, ∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ n : ℕ, 4 ≤ n →
      c * circleLpQuasinorm p (dirichletKernelPlus n) ≤
        circleLpQuasinorm p (dirichletKernelPlus (2 ^ (Nat.log 2 n - 1) - 1)) := by
  let c₀ : ℝ := Real.sqrt 2 * (1 - Real.exp (-1)) ^ 2 / (4 * π)
  have hexp_pos : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_one_pos
  have hc₀_pos : 0 < c₀ := by positivity
  have hlog40_pos : 0 < Real.log 40 := Real.log_pos (by norm_num)
  refine ⟨min (c₀ / 4) (Real.log 40)⁻¹, lt_min (by positivity) (inv_pos.mpr hlog40_pos), ?_⟩
  intro p hp n hn
  set k : ℕ := Nat.log 2 n
  have hk2 : 2 ≤ k := Nat.le_log_of_pow_le one_lt_two (by simpa using hn)
  have hn_lt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two n
  have hup := circleLpQuasinorm_dirichletKernelPlus_le hp.1 hp.2 (by omega : 1 ≤ n)
  by_cases hk_eq2 : k = 2
  · have hm : 2 ^ (k - 1) - 1 = 1 := by rw [hk_eq2]; norm_num
    rw [hm, circleLpQuasinorm_dirichletKernelPlus_one (by linarith [hp.1])]
    have hn_le8 : (n : ℝ) ≤ 8 := by
      have : n < 8 := by simpa [hk_eq2] using hn_lt
      exact_mod_cast this.le
    have hlog_le : Real.log (5 * (n : ℝ)) ≤ Real.log 40 :=
      Real.log_le_log (by positivity) (by linarith)
    calc min (c₀ / 4) (Real.log 40)⁻¹ * circleLpQuasinorm p (dirichletKernelPlus n)
        ≤ (Real.log 40)⁻¹ * Real.log (5 * (n : ℝ)) :=
          mul_le_mul (min_le_right _ _) (hup.trans (min_le_right _ _))
            (circleLpQuasinorm_nonneg p _) (inv_nonneg.mpr hlog40_pos.le)
      _ ≤ (Real.log 40)⁻¹ * Real.log 40 :=
          mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hlog40_pos.le)
      _ = 1 := inv_mul_cancel₀ hlog40_pos.ne'
  · have hk3 : 3 ≤ k := by omega
    set t : ℕ := 2 ^ (k - 1)
    have ht4 : 4 ≤ t := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right two_pos (by omega)
    set m : ℕ := t - 1
    have hm3 : 3 ≤ m := by omega
    have hlow := le_circleLpQuasinorm_dirichletKernelPlus hp.1 hp.2 (n := m) (by omega)
    have h5n_le : 5 * (n : ℝ) ≤ (m : ℝ) ^ (4 : ℕ) := by
      have hpow : 2 ^ (k + 1) = 4 * t := by
        have hk_eq : k + 1 = 2 + (k - 1) := by omega
        rw [hk_eq, pow_add]; dsimp only [t]; ring
      have hnat : 5 * n ≤ m ^ 4 := by
        have h1 : 5 * n ≤ 20 * t := by omega
        have ht_eq : t = m + 1 := by omega
        have hm_sq : 9 ≤ m * m := by nlinarith
        have hm_cube : 27 ≤ m * m * m := by nlinarith
        have h2 : 20 * (m + 1) ≤ m ^ 4 := by
          rw [show m ^ 4 = m * (m * m * m) by ring]; nlinarith
        omega
      exact_mod_cast hnat
    have hlog_le : Real.log (5 * (n : ℝ)) ≤ 4 * Real.log (m : ℝ) := by
      calc Real.log (5 * (n : ℝ))
          ≤ Real.log ((m : ℝ) ^ (4 : ℕ)) := Real.log_le_log (by positivity) h5n_le
        _ = 4 * Real.log (m : ℝ) := by rw [Real.log_pow]; norm_num
    have hmin_le : min (2 * (1 - p)⁻¹) (Real.log (5 * (n : ℝ))) ≤
        4 * min ((1 - p)⁻¹) (Real.log (m : ℝ)) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
      refine le_min ?_ ((min_le_right _ _).trans hlog_le)
      exact (min_le_left _ _).trans (by linarith [inv_pos.mpr (by linarith [hp.2] : 0 < 1 - p)])
    calc min (c₀ / 4) (Real.log 40)⁻¹ * circleLpQuasinorm p (dirichletKernelPlus n)
        ≤ (c₀ / 4) * min (2 * (1 - p)⁻¹) (Real.log (5 * (n : ℝ))) :=
          mul_le_mul (min_le_left _ _) hup (circleLpQuasinorm_nonneg p _) (by positivity)
      _ ≤ (c₀ / 4) * (4 * min ((1 - p)⁻¹) (Real.log (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hmin_le (by positivity)
      _ = c₀ * min ((1 - p)⁻¹) (Real.log (m : ℝ)) := by ring
      _ ≤ circleLpQuasinorm p (dirichletKernelPlus m) := hlow

/-- Dyadic comparison estimate for Section 6 (`\label{povedenie}`): there is a constant `c > 0`
independent of `p ∈ [1/2, 1)` and `k ≥ 2` such that
`c * ‖D_{2^k}^+‖_{H^p} ≤ ‖D_{2^{k-1} - 1}^+‖_{H^p}`. -/
theorem exists_const_dirichletKernelPlus_dyadic_le :
    ∃ c > 0, ∀ p ∈ Set.Ico (1 / 2 : ℝ) 1, ∀ k : ℕ, 2 ≤ k →
      c * circleLpQuasinorm p (dirichletKernelPlus (2 ^ k)) ≤
        circleLpQuasinorm p (dirichletKernelPlus (2 ^ (k - 1) - 1)) := by
  obtain ⟨c, hc, h⟩ := exists_const_dirichletKernelPlus_natLog_le
  refine ⟨c, hc, fun p hp k hk ↦ ?_⟩
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right two_pos hk
  simpa [Nat.log_pow one_lt_two] using h p hp (2 ^ k) h4

end

end

end Papers.arxiv_2402_08045
