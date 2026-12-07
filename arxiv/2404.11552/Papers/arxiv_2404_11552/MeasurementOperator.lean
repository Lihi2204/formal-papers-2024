module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Abhishek, Thilo Strauss, Taufiquar
   Khan, "Simultaneous Estimation of Piecewise Constant Coefficients in Elliptic PDEs via
   Bayesian Level-Set Methods", arXiv:2404.11552 (v2), https://arxiv.org/abs/2404.11552.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2404_11552.EllipticForward
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Lax--Milgram Well-Posedness, Parameter Space, and Continuity of the Measurement Operator

This module proves boundedness and coercivity of the coupled bilinear form $B$ (Lemma 3.1),
existence and uniqueness of weak solutions via Lax--Milgram (Theorem 3.2), defines the
measurement operator $\mathcal{M}$ and boundary electrode projection $\Pi$ (Remark 3.7),
formalizes the piecewise-constant admissible parameter space $\mathcal{A}(\Omega)$
(Definition 3.3), establishes perturbation and uniform ellipticity bounds (Eqs. (3.24) and
(5.6)--(5.7)), and proves continuity in measure of $\mathcal{M}$ and $\Pi \circ \mathcal{M}$
(Theorem 3.4).

## Main declarations

* `Papers.«arxiv-2404.11552».lemma_3_2_bounded`, `Papers.«arxiv-2404.11552».lemma_3_2_coercive`,
  `Papers.«arxiv-2404.11552».dotBilinForm_isCoercive`: boundedness and coercivity of the bilinear
  form $B$ on $\mathbb{H} = H^1(\Omega) \oplus \mathbb{R}^L$ (Lemma 3.1).
* `Papers.«arxiv-2404.11552».theorem_3_4_existsUnique`, `Papers.«arxiv-2404.11552».measurementOp`,
  `Papers.«arxiv-2404.11552».electrodeProj`, `Papers.«arxiv-2404.11552».boundaryForwardOp`:
  Lax--Milgram well-posedness and forward measurement operators (Theorem 3.2, Remark 3.7).
* `Papers.«arxiv-2404.11552».IsAdmissibleParameter`: piecewise-constant uniformly elliptic
  coefficient space $\mathcal{A}(\Omega)$ (Definition 3.3).
* `Papers.«arxiv-2404.11552».starNorm_measurementOp_sub_le`,
  `Papers.«arxiv-2404.11552».starNorm_measurementOp_le_of_lowerBound`: stability and uniform
  a priori bounds (Eqs. `(3.24)`, `(5.6)`).
* `Papers.«arxiv-2404.11552».theorem_3_6`: continuity in measure of $\mathcal{M}$ and
  $\Pi \circ \mathcal{M}$ on uniformly elliptic admissible sequences (Theorem 3.4).

## Source correspondence

* `interacttfssample.tex`:
  Section 3 (Lemma 3.1, Theorem 3.2, Definition 3.3, Theorem 3.4, Remark 3.7) and Section 5
  (Eq. `(5.6)`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11552

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

noncomputable section

section PrivateMeasureHelpers

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma cauchy_schwarz_three (x₁ x₂ x₃ y₁ y₂ y₃ r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = r ^ 2) (hy : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = s ^ 2) :
    x₁ * y₁ + x₂ * y₂ + x₃ * y₃ ≤ r * s := by
  by_cases hneg : x₁ * y₁ + x₂ * y₂ + x₃ * y₃ < 0
  · exact le_trans hneg.le (mul_nonneg hr hs)
  · have hnn : 0 ≤ x₁ * y₁ + x₂ * y₂ + x₃ * y₃ := not_lt.mp hneg
    have hsq : (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) ^ 2 ≤ (r * s) ^ 2 := by
      rw [mul_pow, ← hx, ← hy]
      nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁), sq_nonneg (x₁ * y₃ - x₃ * y₁),
        sq_nonneg (x₂ * y₃ - x₃ * y₂)]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hnn, Real.sqrt_sq (mul_nonneg hr hs)] at hrt

private lemma lp_norm_sq_eq_integral {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : Lp F 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  exact real_inner_self_eq_norm_sq (f x)

private lemma lp_integral_mul_norm_le {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f g : Lp F 2 μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ ‖f‖ * ‖g‖ := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (Lp.memLp f).norm (Lp.memLp g).norm
  have hrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _),
    ← lp_norm_sq_eq_integral f, ← lp_norm_sq_eq_integral g,
    Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq (norm_nonneg g)] at hrt
  exact hrt

private lemma integrableOn_sq_trace_sub {L : ℕ} (D : ElectrodeDomain E L)
    (u : W1p volume D.omega 2) (c : ℝ) (l : Fin L) :
    IntegrableOn (fun x ↦ (traceOp D u x - c) ^ 2) (D.electrodes l) (surfaceMeasure D) := by
  have ht2 : IntegrableOn (fun x ↦ (traceOp D u x) ^ 2) (D.electrodes l) (surfaceMeasure D) := by
    have h := (Lp.memLp (traceOp D u)).integrable_norm_pow (by norm_num)
    simpa only [Real.norm_eq_abs, sq_abs] using h.integrableOn
  have hc2 : IntegrableOn (fun _ : Amb E ↦ c ^ 2) (D.electrodes l) (surfaceMeasure D) :=
    integrableOn_const (hs := surfaceMeasure_electrodes_ne_top D l)
  have ht1 : IntegrableOn (fun x ↦ traceOp D u x) (D.electrodes l) (surfaceMeasure D) := by
    have hfin : Fact (surfaceMeasure D (D.electrodes l) < ∞) :=
      ⟨(surfaceMeasure_electrodes_ne_top D l).lt_top⟩
    have hm : MemLp (traceOp D u) 1 ((surfaceMeasure D).restrict (D.electrodes l)) :=
      ((Lp.memLp (traceOp D u)).restrict (D.electrodes l)).mono_exponent one_le_two
    exact hm.integrable le_rfl
  have h_eq : (fun x ↦ (traceOp D u x - c) ^ 2) =
      fun x ↦ (traceOp D u x) ^ 2 + c ^ 2 - (2 * c) * traceOp D u x := by
    ext x; ring
  rw [h_eq]
  exact (ht2.add hc2).sub (ht1.const_mul (2 * c))

private lemma integrable_coeff_mul_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a f : α → ℝ} {M : ℝ} (ha_meas : AEStronglyMeasurable a μ)
    (ha_ub : ∀ᵐ x ∂μ, |a x| ≤ M) (hf_int : Integrable (fun x ↦ f x ^ 2) μ) :
    Integrable (fun x ↦ a x * f x ^ 2) μ := by
  let M' := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  refine (hf_int.norm.const_mul M').mono' (ha_meas.mul hf_int.aestronglyMeasurable) ?_
  filter_upwards [ha_ub] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul (hx.trans (le_max_left M 0)) le_rfl (abs_nonneg _) hM'_nn

private lemma integrable_coeff_mul_inner {α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {a : α → ℝ} {M : ℝ}
    (ha_meas : AEStronglyMeasurable a μ) (ha_ub : ∀ᵐ x ∂μ, |a x| ≤ M)
    (f g : Lp G 2 μ) :
    Integrable (fun x ↦ a x * ⟪f x, g x⟫_ℝ) μ := by
  let M' := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hfg : Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
    (Lp.memLp f).integrable_inner (Lp.memLp g)
  refine (hfg.norm.const_mul M').mono' (ha_meas.mul hfg.aestronglyMeasurable) ?_
  filter_upwards [ha_ub] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hx.trans (le_max_left M 0)) le_rfl (abs_nonneg _) hM'_nn

private lemma integrable_coeff_mul_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : α → ℝ} {M : ℝ} (ha_meas : AEStronglyMeasurable a μ)
    (ha_ub : ∀ᵐ x ∂μ, |a x| ≤ M) (f g : Lp ℝ 2 μ) :
    Integrable (fun x ↦ a x * (f x * g x)) μ := by
  let M' := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hfg : Integrable (fun x ↦ f x * g x) μ :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  refine (hfg.norm.const_mul M').mono' (ha_meas.mul hfg.aestronglyMeasurable) ?_
  filter_upwards [ha_ub] with x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hx.trans (le_max_left M 0)) le_rfl (abs_nonneg _) hM'_nn

private lemma integral_sq_gradient_le_starNormSq {L : ℕ} (D : ElectrodeDomain E L)
    (w : StateSpace D) :
    ∫ x in D.omega, ‖W1p.gradient w.ofLp.1 x‖ ^ 2 ≤ starNormSq D w := by
  have hgrad : ∫ x in D.omega, ‖W1p.gradient w.ofLp.1 x‖ ^ 2 = ‖W1p.gradient w.ofLp.1‖ ^ 2 :=
    (lp_norm_sq_eq_integral (W1p.gradient w.ofLp.1)).symm
  have hw1 : ‖w.ofLp.1‖ ^ 2 = ‖W1p.value w.ofLp.1‖ ^ 2 + ‖W1p.gradient w.ofLp.1‖ ^ 2 := by
    simpa [W1p.value_coe, W1p.gradient_coe] using
      Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (w.ofLp.1 : Sobolev1JetLp volume D.omega 2)
  rw [hgrad, starNormSq_def]
  have hbnd : 0 ≤ ∑ l : Fin L,
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith [sq_nonneg ‖W1p.value w.ofLp.1‖]

private lemma integral_sq_value_le_starNormSq {L : ℕ} (D : ElectrodeDomain E L)
    (w : StateSpace D) :
    ∫ x in D.omega, (W1p.value w.ofLp.1 x) ^ 2 ≤ starNormSq D w := by
  have hval : ∫ x in D.omega, (W1p.value w.ofLp.1 x) ^ 2 = ‖W1p.value w.ofLp.1‖ ^ 2 := by
    rw [lp_norm_sq_eq_integral (W1p.value w.ofLp.1)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, sq_abs]
  have hw1 : ‖w.ofLp.1‖ ^ 2 = ‖W1p.value w.ofLp.1‖ ^ 2 + ‖W1p.gradient w.ofLp.1‖ ^ 2 := by
    simpa [W1p.value_coe, W1p.gradient_coe] using
      Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (w.ofLp.1 : Sobolev1JetLp volume D.omega 2)
  rw [hval, starNormSq_def]
  have hbnd : 0 ≤ ∑ l : Fin L,
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  linarith [sq_nonneg ‖W1p.gradient w.ofLp.1‖]

private lemma norm_snd_le_hNorm {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    ‖w.ofLp.2‖ ≤ hNorm D w := by
  rw [hNorm_def]
  linarith [norm_nonneg w.ofLp.1]

end PrivateMeasureHelpers

section Lemma32AndTheorem34

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Lemma 3.1 (boundedness in energy norm)**: for measurable coefficients bounded a.e. by $M$,
$|B(w, z; a, b)| \le \max(M, 1) \|w\|_* \|z\|_*$. -/
theorem abs_dotBilinForm_le_starNorm {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (w z : StateSpace D) :
    |dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z| ≤
      max M 1 * starNorm D w * starNorm D z := by
  rw [dotBilinForm_apply]
  let M₁ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have ha_int := integrable_coeff_mul_inner ha_meas ha_ub
    (W1p.gradient w.ofLp.1) (W1p.gradient z.ofLp.1)
  have hb_int := integrable_coeff_mul_prod hb_meas hb_ub
    (W1p.value w.ofLp.1) (W1p.value z.ofLp.1)
  have hg_cs : |∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ| ≤
      M₁ * ‖W1p.gradient w.ofLp.1‖ * ‖W1p.gradient z.ofLp.1‖ := by
    have h1 : |∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ| ≤
        ∫ x in D.omega, M₁ * (‖W1p.gradient w.ofLp.1 x‖ * ‖W1p.gradient z.ofLp.1 x‖) := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae ha_int.abs
        (((Lp.memLp (W1p.gradient w.ofLp.1)).norm.integrable_mul
          (Lp.memLp (W1p.gradient z.ofLp.1)).norm).const_mul M₁) ?_)
      filter_upwards [ha_ub] with x hx
      rw [abs_mul]
      exact mul_le_mul (hx.trans (le_max_left M 1)) (abs_real_inner_le_norm _ _)
        (abs_nonneg _) hM₁_pos.le
    have h2 := lp_integral_mul_norm_le (W1p.gradient w.ofLp.1) (W1p.gradient z.ofLp.1)
    rw [integral_const_mul] at h1
    nlinarith [norm_nonneg (W1p.gradient w.ofLp.1), norm_nonneg (W1p.gradient z.ofLp.1)]
  have hv_cs : |∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)| ≤
      M₁ * ‖W1p.value w.ofLp.1‖ * ‖W1p.value z.ofLp.1‖ := by
    have h1 : |∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)| ≤
        ∫ x in D.omega, M₁ * (‖W1p.value w.ofLp.1 x‖ * ‖W1p.value z.ofLp.1 x‖) := by
      refine abs_integral_le_integral_abs.trans (integral_mono_ae hb_int.abs
        (((Lp.memLp (W1p.value w.ofLp.1)).norm.integrable_mul
          (Lp.memLp (W1p.value z.ofLp.1)).norm).const_mul M₁) ?_)
      filter_upwards [hb_ub] with x hx
      rw [abs_mul, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (hx.trans (le_max_left M 1)) le_rfl
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hM₁_pos.le
    have h2 := lp_integral_mul_norm_le (W1p.value w.ofLp.1) (W1p.value z.ofLp.1)
    rw [integral_const_mul] at h1
    nlinarith [norm_nonneg (W1p.value w.ofLp.1), norm_nonneg (W1p.value z.ofLp.1)]
  let x₁ := ‖W1p.gradient w.ofLp.1‖
  let x₂ := ‖W1p.value w.ofLp.1‖
  let x₃ := √(∑ l : Fin L,
    ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D)
  let y₁ := ‖W1p.gradient z.ofLp.1‖
  let y₂ := ‖W1p.value z.ofLp.1‖
  let y₃ := √(∑ l : Fin L,
    ∫ x in D.electrodes l, (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D)
  have hbnd_cs : |∑ l : Fin L, (1 / 2 : ℝ) *
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
        (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D| ≤ M₁ * x₃ * y₃ := by
    have hterm : ∀ l : Fin L,
        |(1 / 2 : ℝ) * ∫ x in D.electrodes l,
          (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
            (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D| ≤
          M₁ * (√(∫ x in D.electrodes l,
              (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D) *
            √(∫ x in D.electrodes l,
              (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D)) := by
      intro l
      have hw2 := integrableOn_sq_trace_sub D w.ofLp.1 (w.ofLp.2 l) l
      have hz2 := integrableOn_sq_trace_sub D z.ofLp.1 (z.ofLp.2 l) l
      have hm1 : AEStronglyMeasurable (fun x ↦ traceOp D w.ofLp.1 x - w.ofLp.2 l)
          ((surfaceMeasure D).restrict (D.electrodes l)) :=
        ((Lp.aestronglyMeasurable (traceOp D w.ofLp.1)).restrict).sub aestronglyMeasurable_const
      have hm2 : AEStronglyMeasurable (fun x ↦ traceOp D z.ofLp.1 x - z.ofLp.2 l)
          ((surfaceMeasure D).restrict (D.electrodes l)) :=
        ((Lp.aestronglyMeasurable (traceOp D z.ofLp.1)).restrict).sub aestronglyMeasurable_const
      have hcs := Real.sqrt_le_sqrt (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
        ((memLp_two_iff_integrable_sq hm1).mpr hw2) ((memLp_two_iff_integrable_sq hm2).mpr hz2))
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
      have hM₁_ge : (1 / 2 : ℝ) ≤ M₁ := le_trans (by norm_num) (le_max_right M 1)
      exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans
        (mul_le_mul_of_nonneg_right hM₁_ge
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    have hfin_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin L))
      (fun l ↦ √(∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D))
      (fun l ↦ √(∫ x in D.electrodes l, (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D))
    simp_rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hfin_cs
    have hrt := Real.sqrt_le_sqrt hfin_cs
    have hsum_nn : 0 ≤ ∑ l : Fin L,
        √(∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D) *
          √(∫ x in D.electrodes l, (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D) :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sqrt_sq hsum_nn,
      Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)] at hrt
    calc |∑ l : Fin L, (1 / 2 : ℝ) *
            ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D|
        ≤ ∑ l : Fin L, |(1 / 2 : ℝ) *
            ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
              (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l : Fin L, M₁ *
            (√(∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D) *
              √(∫ x in D.electrodes l,
                (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D)) :=
          Finset.sum_le_sum fun l _ ↦ hterm l
      _ = M₁ * ∑ l : Fin L,
            √(∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D) *
              √(∫ x in D.electrodes l,
                (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D) := by
          rw [← Finset.mul_sum]
      _ ≤ M₁ * (x₃ * y₃) := mul_le_mul_of_nonneg_left hrt hM₁_pos.le
      _ = M₁ * x₃ * y₃ := by ring
  have hx_sq : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 = starNorm D w ^ 2 := by
    rw [sq_starNorm, starNormSq_def]
    have hw_h1 : ‖w.ofLp.1‖ ^ 2 = x₂ ^ 2 + x₁ ^ 2 := by
      dsimp [x₁, x₂]
      simpa [W1p.value_coe, W1p.gradient_coe] using
        Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
          (w.ofLp.1 : Sobolev1JetLp volume D.omega 2)
    have hx3_sq : x₃ ^ 2 = ∑ l : Fin L,
        ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have hy_sq : y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = starNorm D z ^ 2 := by
    rw [sq_starNorm, starNormSq_def]
    have hz_h1 : ‖z.ofLp.1‖ ^ 2 = y₂ ^ 2 + y₁ ^ 2 := by
      dsimp [y₁, y₂]
      simpa [W1p.value_coe, W1p.gradient_coe] using
        Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
          (z.ofLp.1 : Sobolev1JetLp volume D.omega 2)
    have hy3_sq : y₃ ^ 2 = ∑ l : Fin L,
        ∫ x in D.electrodes l, (traceOp D z.ofLp.1 x - z.ofLp.2 l) ^ 2 ∂surfaceMeasure D :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    linarith
  have h_cs3 : x₁ * y₁ + x₂ * y₂ + x₃ * y₃ ≤ starNorm D w * starNorm D z :=
    cauchy_schwarz_three x₁ x₂ x₃ y₁ y₂ y₃ (starNorm D w) (starNorm D z)
      (starNorm_nonneg D w) (starNorm_nonneg D z) hx_sq hy_sq
  let A₁ := ∫ x in D.omega, a x * ⟪W1p.gradient w.ofLp.1 x, W1p.gradient z.ofLp.1 x⟫_ℝ
  let A₂ := ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x * W1p.value z.ofLp.1 x)
  let A₃ := ∑ l : Fin L, (1 / 2 : ℝ) *
    ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) *
      (traceOp D z.ofLp.1 x - z.ofLp.2 l) ∂surfaceMeasure D
  have h_tri : |A₁ + A₂ + A₃| ≤ |A₁| + |A₂| + |A₃| :=
    (abs_add_le (A₁ + A₂) A₃).trans (add_le_add (abs_add_le A₁ A₂) le_rfl)
  have h_sum_le : |A₁| + |A₂| + |A₃| ≤ M₁ * x₁ * y₁ + M₁ * x₂ * y₂ + M₁ * x₃ * y₃ :=
    add_le_add_three hg_cs hv_cs hbnd_cs
  have h_prod_le : M₁ * x₁ * y₁ + M₁ * x₂ * y₂ + M₁ * x₃ * y₃ ≤
      max M 1 * starNorm D w * starNorm D z := by
    calc M₁ * x₁ * y₁ + M₁ * x₂ * y₂ + M₁ * x₃ * y₃
        = M₁ * (x₁ * y₁ + x₂ * y₂ + x₃ * y₃) := by ring
      _ ≤ M₁ * (starNorm D w * starNorm D z) := mul_le_mul_of_nonneg_left h_cs3 hM₁_pos.le
      _ = max M 1 * starNorm D w * starNorm D z := by dsimp [M₁]; ring
  exact h_tri.trans (h_sum_le.trans h_prod_le)

/-- **Lemma 3.1 (boundedness, Eq. (3.12))**: there exists $\gamma > 0$ independent of
$(u, U), (v, V) \in \mathbb{H}$ such that
$|B((u, U), (v, V))| \le \gamma \|(u, U)\|_{\mathbb{H}} \|(v, V)\|_{\mathbb{H}}$. -/
theorem lemma_3_2_bounded {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ w z : StateSpace D,
      |dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z| ≤ γ * hNorm D w * hNorm D z := by
  obtain ⟨c, C, hc, _, hnorm⟩ := lemma_3_2_norm_equiv D
  refine ⟨max M 1 / c ^ 2, by positivity, fun w z ↦ ?_⟩
  have h1 := abs_dotBilinForm_le_starNorm D a b ha_meas hb_meas ha_ub hb_ub w z
  have hw : starNorm D w ≤ hNorm D w / c := (le_div_iff₀' hc).mpr (hnorm w).1
  have hz : starNorm D z ≤ hNorm D z / c := (le_div_iff₀' hc).mpr (hnorm z).1
  have hM₁ : 0 ≤ max M 1 := le_trans zero_le_one (le_max_right M 1)
  calc |dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z|
      ≤ max M 1 * starNorm D w * starNorm D z := h1
    _ ≤ max M 1 * (hNorm D w / c) * (hNorm D z / c) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hw hM₁) hz (starNorm_nonneg D z)
          (mul_nonneg hM₁ (div_nonneg (le_trans (mul_nonneg hc.le (starNorm_nonneg D w))
            (hnorm w).1) hc.le))
    _ = max M 1 / c ^ 2 * hNorm D w * hNorm D z := by ring

/-- Explicit energy-norm lower bound $\min(m, 1/2) \|w\|_*^2 \le B(w, w; a, b)$ for coefficients
satisfying $m \le a, b$ a.e. on $\Omega$. -/
theorem min_mul_starNormSq_le_dotBilinForm {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ)
    {m M : ℝ}
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (w : StateSpace D) :
    min m (1 / 2) * starNormSq D w ≤ dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w w := by
  rw [dotBilinForm_self, starNormSq_def]
  have hg_sq_int : Integrable (fun x ↦ ‖W1p.gradient w.ofLp.1 x‖ ^ 2) (volume.restrict D.omega) :=
    (Lp.memLp (W1p.gradient w.ofLp.1)).integrable_norm_pow (by norm_num)
  have hv_sq_int : Integrable (fun x ↦ (W1p.value w.ofLp.1 x) ^ 2) (volume.restrict D.omega) := by
    have h := (Lp.memLp (W1p.value w.ofLp.1)).integrable_norm_pow (by norm_num)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hg_a_int := integrable_coeff_mul_sq ha_meas ha_ub hg_sq_int
  have hv_b_int := integrable_coeff_mul_sq hb_meas hb_ub hv_sq_int
  have hg_le : m * ‖W1p.gradient w.ofLp.1‖ ^ 2 ≤
      ∫ x in D.omega, a x * ‖W1p.gradient w.ofLp.1 x‖ ^ 2 := by
    calc m * ‖W1p.gradient w.ofLp.1‖ ^ 2
        = ∫ x in D.omega, m * ‖W1p.gradient w.ofLp.1 x‖ ^ 2 := by
          rw [integral_const_mul, ← lp_norm_sq_eq_integral]
      _ ≤ ∫ x in D.omega, a x * ‖W1p.gradient w.ofLp.1 x‖ ^ 2 := by
          refine integral_mono_ae (hg_sq_int.const_mul m) hg_a_int ?_
          filter_upwards [ha_lb] with x hx
          exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hv_le : m * ‖W1p.value w.ofLp.1‖ ^ 2 ≤
      ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x) ^ 2 := by
    calc m * ‖W1p.value w.ofLp.1‖ ^ 2
        = ∫ x in D.omega, m * (W1p.value w.ofLp.1 x) ^ 2 := by
          rw [integral_const_mul, lp_norm_sq_eq_integral (W1p.value w.ofLp.1)]
          congr 1
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ∫ x in D.omega, b x * (W1p.value w.ofLp.1 x) ^ 2 := by
          refine integral_mono_ae (hv_sq_int.const_mul m) hv_b_int ?_
          filter_upwards [hb_lb] with x hx
          exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  have hw1 : ‖w.ofLp.1‖ ^ 2 = ‖W1p.value w.ofLp.1‖ ^ 2 + ‖W1p.gradient w.ofLp.1‖ ^ 2 := by
    simpa [W1p.value_coe, W1p.gradient_coe] using
      Sobolev1JetLp.norm_sq_eq_norm_value_sq_add_norm_gradient_sq
        (w.ofLp.1 : Sobolev1JetLp volume D.omega 2)
  have hdom : min m (1 / 2) * ‖w.ofLp.1‖ ^ 2 ≤
      (∫ x in D.omega, a x * ‖W1p.gradient w.ofLp.1 x‖ ^ 2) +
        (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x) ^ 2) := by
    calc min m (1 / 2) * ‖w.ofLp.1‖ ^ 2
        ≤ m * ‖w.ofLp.1‖ ^ 2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      _ = m * ‖W1p.gradient w.ofLp.1‖ ^ 2 + m * ‖W1p.value w.ofLp.1‖ ^ 2 := by rw [hw1]; ring
      _ ≤ (∫ x in D.omega, a x * ‖W1p.gradient w.ofLp.1 x‖ ^ 2) +
            (∫ x in D.omega, b x * (W1p.value w.ofLp.1 x) ^ 2) := add_le_add hg_le hv_le
  have hbnd : min m (1 / 2) * ∑ l : Fin L,
      ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D ≤
      ∑ l : Fin L, (1 / 2 : ℝ) *
        ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (integral_nonneg fun _ ↦ sq_nonneg _)
  calc min m (1 / 2) * (‖w.ofLp.1‖ ^ 2 + ∑ l : Fin L,
          ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D)
      = min m (1 / 2) * ‖w.ofLp.1‖ ^ 2 + min m (1 / 2) * ∑ l : Fin L,
          ∫ x in D.electrodes l, (traceOp D w.ofLp.1 x - w.ofLp.2 l) ^ 2 ∂surfaceMeasure D := by
        ring
    _ ≤ _ := add_le_add hdom hbnd

/-- **Lemma 3.1 (coercivity, Eq. (3.13))**: for $0 < m \le a, b$, there exists $\delta > 0$
independent of $(u, U) \in \mathbb{H}$ such that
$\delta \|(u, U)\|_{\mathbb{H}}^2 \le B((u, U), (u, U))$. -/
theorem lemma_3_2_coercive {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : StateSpace D,
      δ * hNorm D w ^ 2 ≤ dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w w := by
  obtain ⟨_, C, _, hC, hnorm⟩ := lemma_3_2_norm_equiv D
  have hmin_pos : 0 < min m (1 / 2) := lt_min hm (by norm_num)
  refine ⟨min m (1 / 2) / C ^ 2, by positivity, fun w ↦ ?_⟩
  have h1 := min_mul_starNormSq_le_dotBilinForm D a b ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub w
  have hw_sq : hNorm D w ^ 2 ≤ C ^ 2 * starNormSq D w := by
    calc hNorm D w ^ 2
        ≤ (C * starNorm D w) ^ 2 :=
          pow_le_pow_left₀ (by rw [hNorm_def]; positivity) (hnorm w).2 2
      _ = C ^ 2 * starNormSq D w := by rw [mul_pow, sq_starNorm]
  calc min m (1 / 2) / C ^ 2 * hNorm D w ^ 2
      ≤ min m (1 / 2) / C ^ 2 * (C ^ 2 * starNormSq D w) :=
        mul_le_mul_of_nonneg_left hw_sq (by positivity)
    _ = min m (1 / 2) * starNormSq D w := by field_simp [hC.ne']
    _ ≤ dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w w := h1

/-- Hilbert-space coercivity `IsCoercive` of `dotBilinForm` for Lax--Milgram. -/
theorem dotBilinForm_isCoercive {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M) :
    IsCoercive (dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub) := by
  obtain ⟨δ, hδ, hcoerc⟩ := lemma_3_2_coercive D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub
  refine ⟨δ, hδ, fun w ↦ ?_⟩
  have hnw : ‖w‖ ^ 2 ≤ hNorm D w ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg w) (norm_le_hNorm D w) 2
  calc δ * ‖w‖ * ‖w‖
      = δ * ‖w‖ ^ 2 := by ring
    _ ≤ δ * hNorm D w ^ 2 := mul_le_mul_of_nonneg_left hnw hδ.le
    _ ≤ dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w w := hcoerc w

/-- **Theorem 3.2**: for uniformly elliptic coefficients $0 < m \le a, b \le M$ and any electrode
flux pattern $F \in \mathbb{R}^L$, there exists a unique weak solution $(u, U) \in \mathbb{H}$. -/
theorem theorem_3_4_existsUnique {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) :
    ∃! w : StateSpace D, ∀ z : StateSpace D,
      dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z = fluxFunctional D F z :=
  (dotBilinForm_isCoercive D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub).existsUnique_forall_eq
    (fluxFunctional D F)

/-- **Remark 3.7 (measurement operator $\mathcal{M}_F(a, b)$)**: the unique weak solution in
$\mathbb{H} = H^1(\Omega) \oplus \mathbb{R}^L$ corresponding to coefficients $(a, b)$ and applied
flux pattern $F \in \mathbb{R}^L$. -/
@[expose]
noncomputable def measurementOp {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) : StateSpace D :=
  (dotBilinForm_isCoercive D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub).solutionOfFunctional
    (fluxFunctional D F)

/-- Unfolding equation for `measurementOp`. -/
theorem measurementOp_def {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) :
    measurementOp D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub F =
      (dotBilinForm_isCoercive D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub
        hb_ub).solutionOfFunctional (fluxFunctional D F) := rfl

/-- Variational equation satisfied by `measurementOp`. -/
theorem measurementOp_spec {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) (z : StateSpace D) :
    dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub
      (measurementOp D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub F) z =
      fluxFunctional D F z :=
  (dotBilinForm_isCoercive D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub
    hb_ub).apply_solutionOfFunctional_eq (fluxFunctional D F) z

/-- Uniqueness characterization of `measurementOp`. -/
theorem measurementOp_unique {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) {w : StateSpace D}
    (hw : ∀ z : StateSpace D,
      dotBilinForm D a b ha_meas hb_meas ha_ub hb_ub w z = fluxFunctional D F z) :
    w = measurementOp D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub F :=
  (dotBilinForm_isCoercive D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub
    hb_ub).eq_solutionOfFunctional hw

/-- Boundary electrode voltage projection $\Pi : \mathbb{H} \to \mathbb{R}^L$,
$\Pi(v, V) = V$. -/
@[expose]
def electrodeProj {L : ℕ} (D : ElectrodeDomain E L) :
    StateSpace D →L[ℝ] EuclideanSpace ℝ (Fin L) :=
  WithLp.sndL 2 ℝ (W1p volume D.omega 2) (EuclideanSpace ℝ (Fin L))

/-- Unfolding equation for `electrodeProj`. -/
theorem electrodeProj_def {L : ℕ} (D : ElectrodeDomain E L) :
    electrodeProj D = WithLp.sndL 2 ℝ (W1p volume D.omega 2) (EuclideanSpace ℝ (Fin L)) := rfl

/-- Pointwise evaluation of `electrodeProj`. -/
@[simp]
theorem electrodeProj_apply {L : ℕ} (D : ElectrodeDomain E L) (w : StateSpace D) :
    electrodeProj D w = w.ofLp.2 := rfl

/-- Boundary forward operator $\mathcal{G}_F(a, b) = (\Pi \circ \mathcal{M}_F)(a, b)$ mapping
coefficients $(a, b)$ to electrode voltages in $\mathbb{R}^L$. -/
@[expose]
noncomputable def boundaryForwardOp {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) : EuclideanSpace ℝ (Fin L) :=
  electrodeProj D (measurementOp D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub F)

/-- Unfolding equation for `boundaryForwardOp`. -/
theorem boundaryForwardOp_def {L : ℕ} (D : ElectrodeDomain E L) (a b : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) :
    boundaryForwardOp D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub F =
      electrodeProj D (measurementOp D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub F) := rfl

end Lemma32AndTheorem34

section AdmissibleSpace

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- **Definition 3.3 (admissible parameter space $\mathcal{A}(\Omega)$)**: a measurable function
$f : \Omega \to \mathbb{R}$ is admissible if
$\overline{\Omega} = \bigcup_{i=1}^N \overline{\Omega}_i$
for pairwise disjoint open subsets $\Omega_i \subseteq \Omega$ on each of which $f$ is constant,
and there exist constants $0 < c_m < c_M$ with $c_m < f(x) < c_M$ for all $x \in \Omega$. -/
structure IsAdmissibleParameter {L : ℕ} (D : ElectrodeDomain E L) (f : Amb E → ℝ) : Prop where
  /-- Measurability on $\Omega$ with respect to Lebesgue volume measure. -/
  measurable : AEStronglyMeasurable f (volume.restrict (D.omega : Set (Amb E)))
  /-- Piecewise constancy on a finite open partition $\{\Omega_i\}_{i=1}^N$ covering
  $\overline{\Omega}$. -/
  piecewise_const_partition : ∃ (N : ℕ) (pieces : Fin N → Opens (Amb E)),
    (∀ i, (pieces i : Set (Amb E)) ⊆ (D.omega : Set (Amb E))) ∧
    (Pairwise fun i j ↦ Disjoint (pieces i : Set (Amb E)) (pieces j : Set (Amb E))) ∧
    (closure (D.omega : Set (Amb E)) = ⋃ i, closure (pieces i : Set (Amb E))) ∧
    (∀ i, ∃ c : ℝ, ∀ x ∈ (pieces i : Set (Amb E)), f x = c)
  /-- Uniform strict lower and upper ellipticity bounds $0 < c_m < f(x) < c_M$ on $\Omega$. -/
  exists_bounds : ∃ c_m c_M : ℝ, 0 < c_m ∧
    ∀ x ∈ (D.omega : Set (Amb E)), c_m < f x ∧ f x < c_M

/-- Almost-everywhere ellipticity bounds $0 < c_m \le f(x)$ and $|f(x)| \le c_M$ on $\Omega$
for an admissible parameter $f \in \mathcal{A}(\Omega)$. -/
theorem IsAdmissibleParameter.exists_ae_bounds {L : ℕ} {D : ElectrodeDomain E L} {f : Amb E → ℝ}
    (hf : IsAdmissibleParameter D f) :
    ∃ c_m c_M : ℝ, 0 < c_m ∧
      (∀ᵐ x ∂volume.restrict (D.omega : Set (Amb E)), c_m ≤ f x) ∧
      (∀ᵐ x ∂volume.restrict (D.omega : Set (Amb E)), |f x| ≤ c_M) := by
  obtain ⟨c_m, c_M, hcm, hb⟩ := hf.exists_bounds
  refine ⟨c_m, c_M, hcm, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem D.omega.isOpen.measurableSet] with x hx
    exact (hb x hx).1.le
  · filter_upwards [ae_restrict_mem D.omega.isOpen.measurableSet] with x hx
    obtain ⟨hl, hu⟩ := hb x hx
    rw [abs_of_pos (hcm.trans hl)]
    exact hu.le

/-- Every strictly positive constant function on $\Omega$ belongs to $\mathcal{A}(\Omega)$. -/
theorem isAdmissibleParameter_const {L : ℕ} (D : ElectrodeDomain E L) {c : ℝ} (hc : 0 < c) :
    IsAdmissibleParameter D (fun _ ↦ c) where
  measurable := aestronglyMeasurable_const
  piecewise_const_partition :=
    ⟨1, fun _ ↦ D.omega, fun _ ↦ Subset.rfl,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      (Set.iUnion_const (closure (D.omega : Set (Amb E)))).symm,
      fun _ ↦ ⟨c, fun _ _ ↦ rfl⟩⟩
  exists_bounds := ⟨c / 2, c + 1, half_pos hc, fun _ _ ↦ ⟨half_lt_self hc, lt_add_one c⟩⟩

end AdmissibleSpace

section PerturbationAndContinuity

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma bilin_sub_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (u v z : V) :
    B (u - v) z = B u z - B v z :=
  congrArg (fun f : V →L[ℝ] ℝ ↦ f z) (map_sub B u v)

private lemma add_add_sub_add_add_right (g₁ v₁ g₂ v₂ s : ℝ) :
    (g₁ + v₁ + s) - (g₂ + v₂ + s) = (g₁ - g₂) + (v₁ - v₂) := by
  ring

private lemma dotBilinForm_sub_sol_apply {L : ℕ} (D : ElectrodeDomain E L)
    (a₁ b₁ a₂ b₂ : Amb E → ℝ) {M : ℝ}
    (ha₁_meas : AEStronglyMeasurable a₁ (volume.restrict D.omega))
    (hb₁_meas : AEStronglyMeasurable b₁ (volume.restrict D.omega))
    (ha₁_ub : ∀ᵐ x ∂volume.restrict D.omega, |a₁ x| ≤ M)
    (hb₁_ub : ∀ᵐ x ∂volume.restrict D.omega, |b₁ x| ≤ M)
    (ha₂_meas : AEStronglyMeasurable a₂ (volume.restrict D.omega))
    (hb₂_meas : AEStronglyMeasurable b₂ (volume.restrict D.omega))
    (ha₂_ub : ∀ᵐ x ∂volume.restrict D.omega, |a₂ x| ≤ M)
    (hb₂_ub : ∀ᵐ x ∂volume.restrict D.omega, |b₂ x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L))
    {w₁ w₂ : StateSpace D} (d : StateSpace D)
    (hw₁ : ∀ z, dotBilinForm D a₁ b₁ ha₁_meas hb₁_meas ha₁_ub hb₁_ub w₁ z = fluxFunctional D F z)
    (hw₂ : ∀ z, dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub w₂ z = fluxFunctional D F z) :
    dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub (w₂ - w₁) d =
      (∫ x in D.omega,
          (a₁ x - a₂ x) * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient d.ofLp.1 x⟫_ℝ) +
        (∫ x in D.omega,
          (b₁ x - b₂ x) * (W1p.value w₁.ofLp.1 x * W1p.value d.ofLp.1 x)) := by
  have hlin :
      dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub (w₂ - w₁) d =
        dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub w₂ d -
          dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub w₁ d :=
    bilin_sub_left (dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub) w₂ w₁ d
  have hspec :
      dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub w₂ d =
        dotBilinForm D a₁ b₁ ha₁_meas hb₁_meas ha₁_ub hb₁_ub w₁ d :=
    (hw₂ d).trans (hw₁ d).symm
  have hB₁ := dotBilinForm_apply D a₁ b₁ ha₁_meas hb₁_meas ha₁_ub hb₁_ub w₁ d
  have hB₂ := dotBilinForm_apply D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub w₁ d
  have hdiff :
      dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub (w₂ - w₁) d =
        dotBilinForm D a₁ b₁ ha₁_meas hb₁_meas ha₁_ub hb₁_ub w₁ d -
          dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub w₁ d :=
    hlin.trans (congrArg (· - _) hspec)
  have hdiff2 :
      dotBilinForm D a₁ b₁ ha₁_meas hb₁_meas ha₁_ub hb₁_ub w₁ d -
          dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub w₁ d =
        ((∫ x in D.omega, a₁ x * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient d.ofLp.1 x⟫_ℝ) -
          (∫ x in D.omega, a₂ x * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient d.ofLp.1 x⟫_ℝ)) +
        ((∫ x in D.omega, b₁ x * (W1p.value w₁.ofLp.1 x * W1p.value d.ofLp.1 x)) -
          (∫ x in D.omega, b₂ x * (W1p.value w₁.ofLp.1 x * W1p.value d.ofLp.1 x))) :=
    (congrArg₂ (· - ·) hB₁ hB₂).trans (add_add_sub_add_add_right _ _ _ _ _)
  have ha₁_int := integrable_coeff_mul_inner ha₁_meas ha₁_ub
    (W1p.gradient w₁.ofLp.1) (W1p.gradient d.ofLp.1)
  have ha₂_int := integrable_coeff_mul_inner ha₂_meas ha₂_ub
    (W1p.gradient w₁.ofLp.1) (W1p.gradient d.ofLp.1)
  have hb₁_int := integrable_coeff_mul_prod hb₁_meas hb₁_ub
    (W1p.value w₁.ofLp.1) (W1p.value d.ofLp.1)
  have hb₂_int := integrable_coeff_mul_prod hb₂_meas hb₂_ub
    (W1p.value w₁.ofLp.1) (W1p.value d.ofLp.1)
  have hgrad_sub :
      (∫ x in D.omega, a₁ x * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient d.ofLp.1 x⟫_ℝ) -
        (∫ x in D.omega, a₂ x * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient d.ofLp.1 x⟫_ℝ) =
      ∫ x in D.omega,
        (a₁ x - a₂ x) * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient d.ofLp.1 x⟫_ℝ := by
    rw [← integral_sub ha₁_int ha₂_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  have hval_sub :
      (∫ x in D.omega, b₁ x * (W1p.value w₁.ofLp.1 x * W1p.value d.ofLp.1 x)) -
        (∫ x in D.omega, b₂ x * (W1p.value w₁.ofLp.1 x * W1p.value d.ofLp.1 x)) =
      ∫ x in D.omega,
        (b₁ x - b₂ x) * (W1p.value w₁.ofLp.1 x * W1p.value d.ofLp.1 x) := by
    rw [← integral_sub hb₁_int hb₂_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  exact hdiff.trans (hdiff2.trans (congrArg₂ (· + ·) hgrad_sub hval_sub))

private lemma dotBilinForm_sub_sol_self {L : ℕ} (D : ElectrodeDomain E L)
    (a₁ b₁ a₂ b₂ : Amb E → ℝ) {M : ℝ}
    (ha₁_meas : AEStronglyMeasurable a₁ (volume.restrict D.omega))
    (hb₁_meas : AEStronglyMeasurable b₁ (volume.restrict D.omega))
    (ha₁_ub : ∀ᵐ x ∂volume.restrict D.omega, |a₁ x| ≤ M)
    (hb₁_ub : ∀ᵐ x ∂volume.restrict D.omega, |b₁ x| ≤ M)
    (ha₂_meas : AEStronglyMeasurable a₂ (volume.restrict D.omega))
    (hb₂_meas : AEStronglyMeasurable b₂ (volume.restrict D.omega))
    (ha₂_ub : ∀ᵐ x ∂volume.restrict D.omega, |a₂ x| ≤ M)
    (hb₂_ub : ∀ᵐ x ∂volume.restrict D.omega, |b₂ x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L))
    {w₁ w₂ : StateSpace D}
    (hw₁ : ∀ z, dotBilinForm D a₁ b₁ ha₁_meas hb₁_meas ha₁_ub hb₁_ub w₁ z = fluxFunctional D F z)
    (hw₂ : ∀ z, dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub w₂ z = fluxFunctional D F z) :
    dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub (w₂ - w₁) (w₂ - w₁) =
      (∫ x in D.omega,
          (a₁ x - a₂ x) * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient (w₂ - w₁).ofLp.1 x⟫_ℝ) +
        (∫ x in D.omega,
          (b₁ x - b₂ x) * (W1p.value w₁.ofLp.1 x * W1p.value (w₂ - w₁).ofLp.1 x)) :=
  dotBilinForm_sub_sol_apply D a₁ b₁ a₂ b₂ ha₁_meas hb₁_meas ha₁_ub hb₁_ub
    ha₂_meas hb₂_meas ha₂_ub hb₂_ub F (w₂ - w₁) hw₁ hw₂

private lemma abs_integral_diff_gradient_le {L : ℕ} (D : ElectrodeDomain E L)
    (a₁ a₂ : Amb E → ℝ) {M : ℝ}
    (ha₁_meas : AEStronglyMeasurable a₁ (volume.restrict D.omega))
    (ha₂_meas : AEStronglyMeasurable a₂ (volume.restrict D.omega))
    (ha₁_ub : ∀ᵐ x ∂volume.restrict D.omega, |a₁ x| ≤ M)
    (ha₂_ub : ∀ᵐ x ∂volume.restrict D.omega, |a₂ x| ≤ M)
    (w₁ d : StateSpace D) :
    |∫ x in D.omega, (a₁ x - a₂ x) * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient d.ofLp.1 x⟫_ℝ| ≤
      √(∫ x in D.omega, |a₂ x - a₁ x| ^ 2 * ‖W1p.gradient w₁.ofLp.1 x‖ ^ 2) * starNorm D d := by
  have ha_diff_ub : ∀ᵐ x ∂volume.restrict D.omega, |a₂ x - a₁ x| ≤ 2 * M := by
    filter_upwards [ha₂_ub, ha₁_ub] with x hx₂ hx₁
    calc |a₂ x - a₁ x|
        ≤ |a₂ x| + |a₁ x| := abs_sub _ _
      _ ≤ M + M := add_le_add hx₂ hx₁
      _ = 2 * M := by ring
  let f := fun x ↦ |a₂ x - a₁ x| * ‖W1p.gradient w₁.ofLp.1 x‖
  let g := fun x ↦ ‖W1p.gradient d.ofLp.1 x‖
  have hf_meas : AEStronglyMeasurable f (volume.restrict D.omega) :=
    (ha₂_meas.sub ha₁_meas).norm.mul (Lp.memLp (W1p.gradient w₁.ofLp.1)).norm.aestronglyMeasurable
  have hf_sq : Integrable (fun x ↦ f x ^ 2) (volume.restrict D.omega) := by
    have heq : (fun x ↦ f x ^ 2) =
        fun x ↦ |a₂ x - a₁ x| ^ 2 * ‖W1p.gradient w₁.ofLp.1 x‖ ^ 2 := by
      ext x; dsimp [f]; ring
    rw [heq]
    refine integrable_coeff_mul_sq (M := (2 * M) ^ 2) ((ha₂_meas.sub ha₁_meas).norm.pow 2) ?_
      ((Lp.memLp (W1p.gradient w₁.ofLp.1)).integrable_norm_pow (by norm_num))
    filter_upwards [ha_diff_ub] with x hx
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hf_mem : MemLp f 2 (volume.restrict D.omega) :=
    (memLp_two_iff_integrable_sq hf_meas).mpr hf_sq
  have hg_mem : MemLp g 2 (volume.restrict D.omega) := (Lp.memLp (W1p.gradient d.ofLp.1)).norm
  have hcs := Real.sqrt_le_sqrt
    (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hg_mem)
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)),
    Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs
  have hsq_eq : ∫ x in D.omega, f x ^ 2 =
      ∫ x in D.omega, |a₂ x - a₁ x| ^ 2 * ‖W1p.gradient w₁.ofLp.1 x‖ ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp [f]; ring
  have hg_le : √(∫ x in D.omega, g x ^ 2) ≤ starNorm D d := by
    rw [starNorm_def]
    refine Real.sqrt_le_sqrt ?_
    simpa [g] using integral_sq_gradient_le_starNormSq D d
  have hint_le :
      |∫ x in D.omega, (a₁ x - a₂ x) * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient d.ofLp.1 x⟫_ℝ| ≤
        ∫ x in D.omega, f x * g x := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (integrable_coeff_mul_inner (ha₁_meas.sub ha₂_meas)
        (ha_diff_ub.mono fun x hx ↦ by dsimp only [Pi.sub_apply]; rwa [abs_sub_comm])
        (W1p.gradient w₁.ofLp.1) (W1p.gradient d.ofLp.1)).abs
      (hf_mem.integrable_mul hg_mem) ?_)
    refine ae_of_all _ fun x ↦ ?_
    dsimp only [f, g]
    rw [abs_mul, abs_sub_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (abs_real_inner_le_norm (W1p.gradient w₁.ofLp.1 x) (W1p.gradient d.ofLp.1 x))
      (abs_nonneg _)
  calc |∫ x in D.omega, (a₁ x - a₂ x) * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient d.ofLp.1 x⟫_ℝ|
      ≤ ∫ x in D.omega, f x * g x := hint_le
    _ ≤ √(∫ x in D.omega, f x ^ 2) * √(∫ x in D.omega, g x ^ 2) := hcs
    _ ≤ √(∫ x in D.omega, |a₂ x - a₁ x| ^ 2 * ‖W1p.gradient w₁.ofLp.1 x‖ ^ 2) *
          starNorm D d := by
        rw [hsq_eq]
        exact mul_le_mul_of_nonneg_left hg_le (Real.sqrt_nonneg _)

private lemma abs_integral_diff_value_le {L : ℕ} (D : ElectrodeDomain E L)
    (b₁ b₂ : Amb E → ℝ) {M : ℝ}
    (hb₁_meas : AEStronglyMeasurable b₁ (volume.restrict D.omega))
    (hb₂_meas : AEStronglyMeasurable b₂ (volume.restrict D.omega))
    (hb₁_ub : ∀ᵐ x ∂volume.restrict D.omega, |b₁ x| ≤ M)
    (hb₂_ub : ∀ᵐ x ∂volume.restrict D.omega, |b₂ x| ≤ M)
    (w₁ d : StateSpace D) :
    |∫ x in D.omega, (b₁ x - b₂ x) * (W1p.value w₁.ofLp.1 x * W1p.value d.ofLp.1 x)| ≤
      √(∫ x in D.omega, |b₂ x - b₁ x| ^ 2 * (W1p.value w₁.ofLp.1 x) ^ 2) * starNorm D d := by
  have hb_diff_ub : ∀ᵐ x ∂volume.restrict D.omega, |b₂ x - b₁ x| ≤ 2 * M := by
    filter_upwards [hb₂_ub, hb₁_ub] with x hx₂ hx₁
    calc |b₂ x - b₁ x|
        ≤ |b₂ x| + |b₁ x| := abs_sub _ _
      _ ≤ M + M := add_le_add hx₂ hx₁
      _ = 2 * M := by ring
  let f := fun x ↦ |b₂ x - b₁ x| * |W1p.value w₁.ofLp.1 x|
  let g := fun x ↦ |W1p.value d.ofLp.1 x|
  have hv₁_sq : Integrable (fun x ↦ (W1p.value w₁.ofLp.1 x) ^ 2) (volume.restrict D.omega) := by
    have h := (Lp.memLp (W1p.value w₁.ofLp.1)).integrable_norm_pow (by norm_num)
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hf_meas : AEStronglyMeasurable f (volume.restrict D.omega) :=
    (hb₂_meas.sub hb₁_meas).norm.mul (Lp.memLp (W1p.value w₁.ofLp.1)).norm.aestronglyMeasurable
  have hf_sq : Integrable (fun x ↦ f x ^ 2) (volume.restrict D.omega) := by
    have heq : (fun x ↦ f x ^ 2) =
        fun x ↦ |b₂ x - b₁ x| ^ 2 * (W1p.value w₁.ofLp.1 x) ^ 2 := by
      ext x; dsimp [f]; rw [mul_pow, sq_abs, sq_abs]
    rw [heq]
    refine integrable_coeff_mul_sq (M := (2 * M) ^ 2) ((hb₂_meas.sub hb₁_meas).norm.pow 2)
      ?_ hv₁_sq
    filter_upwards [hb_diff_ub] with x hx
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hf_mem : MemLp f 2 (volume.restrict D.omega) :=
    (memLp_two_iff_integrable_sq hf_meas).mpr hf_sq
  have hg_mem : MemLp g 2 (volume.restrict D.omega) := by
    simpa [g, Real.norm_eq_abs] using (Lp.memLp (W1p.value d.ofLp.1)).norm
  have hcs := Real.sqrt_le_sqrt
    (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hg_mem)
  rw [Real.sqrt_sq (integral_nonneg fun _ ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)),
    Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs
  have hsq_eq : ∫ x in D.omega, f x ^ 2 =
      ∫ x in D.omega, |b₂ x - b₁ x| ^ 2 * (W1p.value w₁.ofLp.1 x) ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp [f]; rw [mul_pow, sq_abs, sq_abs]
  have hg_le : √(∫ x in D.omega, g x ^ 2) ≤ starNorm D d := by
    rw [starNorm_def]
    refine Real.sqrt_le_sqrt ?_
    have heq : (fun x ↦ g x ^ 2) = fun x ↦ (W1p.value d.ofLp.1 x) ^ 2 := by
      ext x; dsimp [g]; exact sq_abs _
    rw [heq]
    exact integral_sq_value_le_starNormSq D d
  have hint_le :
      |∫ x in D.omega, (b₁ x - b₂ x) * (W1p.value w₁.ofLp.1 x * W1p.value d.ofLp.1 x)| ≤
        ∫ x in D.omega, f x * g x := by
    refine abs_integral_le_integral_abs.trans (integral_mono_ae
      (integrable_coeff_mul_prod (hb₁_meas.sub hb₂_meas)
        (hb_diff_ub.mono fun x hx ↦ by dsimp only [Pi.sub_apply]; rwa [abs_sub_comm])
        (W1p.value w₁.ofLp.1) (W1p.value d.ofLp.1)).abs
      (hf_mem.integrable_mul hg_mem) ?_)
    refine ae_of_all _ fun x ↦ ?_
    dsimp [f, g]
    rw [abs_mul, abs_mul, abs_sub_comm, mul_assoc]
  calc |∫ x in D.omega, (b₁ x - b₂ x) * (W1p.value w₁.ofLp.1 x * W1p.value d.ofLp.1 x)|
      ≤ ∫ x in D.omega, f x * g x := hint_le
    _ ≤ √(∫ x in D.omega, f x ^ 2) * √(∫ x in D.omega, g x ^ 2) := hcs
    _ ≤ √(∫ x in D.omega, |b₂ x - b₁ x| ^ 2 * (W1p.value w₁.ofLp.1 x) ^ 2) *
          starNorm D d := by
        rw [hsq_eq]
        exact mul_le_mul_of_nonneg_left hg_le (Real.sqrt_nonneg _)

/-- **Eqs. (3.24) and (5.6) (perturbation bound in energy norm)**: for two uniformly elliptic
coefficient pairs $(a_1, b_1)$ and $(a_2, b_2)$ with common lower bound $m > 0$ and upper bound $M$,
$$\min(m, 1/2)\|\mathcal{M}_F(a_2, b_2) - \mathcal{M}_F(a_1, b_1)\|_*
  \le \Bigl(\int_\Omega |a_2 - a_1|^2 |\nabla u_1|^2\,dx\Bigr)^{1/2}
    + \Bigl(\int_\Omega |b_2 - b_1|^2 |u_1|^2\,dx\Bigr)^{1/2}.$$ -/
theorem starNorm_measurementOp_sub_le {L : ℕ} (D : ElectrodeDomain E L)
    (a₁ b₁ a₂ b₂ : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha₁_meas : AEStronglyMeasurable a₁ (volume.restrict D.omega))
    (hb₁_meas : AEStronglyMeasurable b₁ (volume.restrict D.omega))
    (ha₁_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a₁ x)
    (hb₁_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b₁ x)
    (ha₁_ub : ∀ᵐ x ∂volume.restrict D.omega, |a₁ x| ≤ M)
    (hb₁_ub : ∀ᵐ x ∂volume.restrict D.omega, |b₁ x| ≤ M)
    (ha₂_meas : AEStronglyMeasurable a₂ (volume.restrict D.omega))
    (hb₂_meas : AEStronglyMeasurable b₂ (volume.restrict D.omega))
    (ha₂_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a₂ x)
    (hb₂_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b₂ x)
    (ha₂_ub : ∀ᵐ x ∂volume.restrict D.omega, |a₂ x| ≤ M)
    (hb₂_ub : ∀ᵐ x ∂volume.restrict D.omega, |b₂ x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) :
    let w₁ := measurementOp D a₁ b₁ hm ha₁_meas hb₁_meas ha₁_lb hb₁_lb ha₁_ub hb₁_ub F
    let w₂ := measurementOp D a₂ b₂ hm ha₂_meas hb₂_meas ha₂_lb hb₂_lb ha₂_ub hb₂_ub F
    min m (1 / 2) * starNorm D (w₂ - w₁) ≤
      √(∫ x in D.omega, |a₂ x - a₁ x| ^ 2 * ‖W1p.gradient w₁.ofLp.1 x‖ ^ 2) +
        √(∫ x in D.omega, |b₂ x - b₁ x| ^ 2 * (W1p.value w₁.ofLp.1 x) ^ 2) := by
  intro w₁ w₂
  let d := w₂ - w₁
  have hB_diff := dotBilinForm_sub_sol_self D a₁ b₁ a₂ b₂
    ha₁_meas hb₁_meas ha₁_ub hb₁_ub ha₂_meas hb₂_meas ha₂_ub hb₂_ub F
    (measurementOp_spec D a₁ b₁ hm ha₁_meas hb₁_meas ha₁_lb hb₁_lb ha₁_ub hb₁_ub F)
    (measurementOp_spec D a₂ b₂ hm ha₂_meas hb₂_meas ha₂_lb hb₂_lb ha₂_ub hb₂_ub F)
  have hgrad_term := abs_integral_diff_gradient_le D a₁ a₂ ha₁_meas ha₂_meas ha₁_ub ha₂_ub w₁ d
  have hval_term := abs_integral_diff_value_le D b₁ b₂ hb₁_meas hb₂_meas hb₁_ub hb₂_ub w₁ d
  have hcoerc := min_mul_starNormSq_le_dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas
    ha₂_lb hb₂_lb ha₂_ub hb₂_ub d
  have hquad : min m (1 / 2) * starNorm D d ^ 2 ≤
      (√(∫ x in D.omega, |a₂ x - a₁ x| ^ 2 * ‖W1p.gradient w₁.ofLp.1 x‖ ^ 2) +
        √(∫ x in D.omega, |b₂ x - b₁ x| ^ 2 * (W1p.value w₁.ofLp.1 x) ^ 2)) * starNorm D d := by
    rw [sq_starNorm]
    have htri : dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub d d ≤
        |∫ x in D.omega, (a₁ x - a₂ x) * ⟪W1p.gradient w₁.ofLp.1 x, W1p.gradient d.ofLp.1 x⟫_ℝ| +
          |∫ x in D.omega, (b₁ x - b₂ x) * (W1p.value w₁.ofLp.1 x * W1p.value d.ofLp.1 x)| := by
      rw [hB_diff]
      exact add_le_add (le_abs_self _) (le_abs_self _)
    calc min m (1 / 2) * starNormSq D d
        ≤ dotBilinForm D a₂ b₂ ha₂_meas hb₂_meas ha₂_ub hb₂_ub d d := hcoerc
      _ ≤ _ := htri
      _ ≤ √(∫ x in D.omega, |a₂ x - a₁ x| ^ 2 * ‖W1p.gradient w₁.ofLp.1 x‖ ^ 2) * starNorm D d +
            √(∫ x in D.omega, |b₂ x - b₁ x| ^ 2 * (W1p.value w₁.ofLp.1 x) ^ 2) * starNorm D d :=
          add_le_add hgrad_term hval_term
      _ = _ := by ring
  rcases eq_or_lt_of_le (starNorm_nonneg D d) with hzero | hpos
  · rw [← hzero, mul_zero]
    exact add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · have hquad' : (min m (1 / 2) * starNorm D d) * starNorm D d ≤
        (√(∫ x in D.omega, |a₂ x - a₁ x| ^ 2 * ‖W1p.gradient w₁.ofLp.1 x‖ ^ 2) +
          √(∫ x in D.omega, |b₂ x - b₁ x| ^ 2 * (W1p.value w₁.ofLp.1 x) ^ 2)) * starNorm D d := by
      calc (min m (1 / 2) * starNorm D d) * starNorm D d
          = min m (1 / 2) * starNorm D d ^ 2 := by ring
        _ ≤ _ := hquad
    exact le_of_mul_le_mul_right hquad' hpos

/-- Uniform a priori energy bound on $\mathcal{M}_F(a, b)$ depending only on the lower ellipticity
bound $m > 0$ (independent of the upper bound $M$), used in Eq. (5.7) to bound the forward
operator uniformly over all admissible coefficients. -/
theorem starNorm_measurementOp_le_of_lowerBound {L : ℕ} (D : ElectrodeDomain E L)
    (a b : Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha_meas : AEStronglyMeasurable a (volume.restrict D.omega))
    (hb_meas : AEStronglyMeasurable b (volume.restrict D.omega))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (F : EuclideanSpace ℝ (Fin L)) :
    ∃ C_bound : ℝ, 0 ≤ C_bound ∧
      starNorm D (measurementOp D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub F) ≤ C_bound := by
  obtain ⟨_, C, _, hC, hnorm⟩ := lemma_3_2_norm_equiv D
  have hmin_pos : 0 < min m (1 / 2) := lt_min hm (by norm_num)
  let w := measurementOp D a b hm ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub F
  refine ⟨(‖F‖ * C) / min m (1 / 2), by positivity, ?_⟩
  have hcoerc := min_mul_starNormSq_le_dotBilinForm D a b ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub w
  rw [measurementOp_spec] at hcoerc
  have hflux : fluxFunctional D F w ≤ ‖F‖ * C * starNorm D w := by
    rw [fluxFunctional_apply]
    have h_inner : ∑ l : Fin L, F l * w.ofLp.2 l = ⟪F, w.ofLp.2⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp [mul_comm]
    calc -∑ l : Fin L, F l * w.ofLp.2 l
        ≤ |-∑ l : Fin L, F l * w.ofLp.2 l| := le_abs_self _
      _ = |⟪F, w.ofLp.2⟫_ℝ| := by rw [abs_neg, h_inner]
      _ ≤ ‖F‖ * ‖w.ofLp.2‖ := abs_real_inner_le_norm F w.ofLp.2
      _ ≤ ‖F‖ * hNorm D w := mul_le_mul_of_nonneg_left (norm_snd_le_hNorm D w) (norm_nonneg F)
      _ ≤ ‖F‖ * (C * starNorm D w) := mul_le_mul_of_nonneg_left (hnorm w).2 (norm_nonneg F)
      _ = ‖F‖ * C * starNorm D w := by ring
  rw [le_div_iff₀ hmin_pos]
  rcases eq_or_lt_of_le (starNorm_nonneg D w) with hzero | hpos
  · rw [← hzero, zero_mul]
    positivity
  · have hquad : (starNorm D w * min m (1 / 2)) * starNorm D w ≤
        (‖F‖ * C) * starNorm D w := by
      calc (starNorm D w * min m (1 / 2)) * starNorm D w
          = min m (1 / 2) * starNormSq D w := by rw [← sq_starNorm]; ring
        _ ≤ fluxFunctional D F w := hcoerc
        _ ≤ ‖F‖ * C * starNorm D w := hflux
    exact le_of_mul_le_mul_right hquad hpos

/-- **Theorem 3.4 (continuity in measure)**: let $a, b \in \mathcal{A}(\Omega)$ and let
$(a_n), (b_n)$ be uniformly elliptic sequences in $\mathcal{A}(\Omega)$ ($0 < m \le a_n, b_n \le M$)
converging in measure on $\Omega$ to $a$ and $b$, respectively. Then
$\|\mathcal{M}_F(a_n, b_n) - \mathcal{M}_F(a, b)\|_* \to 0$ and
$(\Pi \circ \mathcal{M}_F)(a_n, b_n) \to (\Pi \circ \mathcal{M}_F)(a, b)$ in $\mathbb{R}^L$. -/
theorem theorem_3_6 {L : ℕ} (D : ElectrodeDomain E L)
    (a b : Amb E → ℝ) (aSeq bSeq : ℕ → Amb E → ℝ) {m M : ℝ}
    (hm : 0 < m)
    (ha : IsAdmissibleParameter D a)
    (hb : IsAdmissibleParameter D b)
    (haSeq : ∀ n, IsAdmissibleParameter D (aSeq n))
    (hbSeq : ∀ n, IsAdmissibleParameter D (bSeq n))
    (ha_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ a x)
    (hb_lb : ∀ᵐ x ∂volume.restrict D.omega, m ≤ b x)
    (ha_ub : ∀ᵐ x ∂volume.restrict D.omega, |a x| ≤ M)
    (hb_ub : ∀ᵐ x ∂volume.restrict D.omega, |b x| ≤ M)
    (haSeq_lb : ∀ n, ∀ᵐ x ∂volume.restrict D.omega, m ≤ aSeq n x)
    (hbSeq_lb : ∀ n, ∀ᵐ x ∂volume.restrict D.omega, m ≤ bSeq n x)
    (haSeq_ub : ∀ n, ∀ᵐ x ∂volume.restrict D.omega, |aSeq n x| ≤ M)
    (hbSeq_ub : ∀ n, ∀ᵐ x ∂volume.restrict D.omega, |bSeq n x| ≤ M)
    (ha_tendsto : TendstoInMeasure (volume.restrict (D.omega : Set (Amb E))) aSeq atTop a)
    (hb_tendsto : TendstoInMeasure (volume.restrict (D.omega : Set (Amb E))) bSeq atTop b)
    (F : EuclideanSpace ℝ (Fin L)) :
    let w₀ := measurementOp D a b hm ha.measurable hb.measurable ha_lb hb_lb ha_ub hb_ub F
    let wSeq := fun n ↦ measurementOp D (aSeq n) (bSeq n) hm
      (haSeq n).measurable (hbSeq n).measurable
      (haSeq_lb n) (hbSeq_lb n) (haSeq_ub n) (hbSeq_ub n) F
    Tendsto (fun n ↦ starNorm D (wSeq n - w₀)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ electrodeProj D (wSeq n) - electrodeProj D w₀) atTop (𝓝 0) := by
  intro w₀ wSeq
  let ha_meas := ha.measurable
  let hb_meas := hb.measurable
  let haSeq_meas := fun n ↦ (haSeq n).measurable
  let hbSeq_meas := fun n ↦ (hbSeq n).measurable
  let μ := volume.restrict (D.omega : Set (Amb E))
  have hmin_pos : 0 < min m (1 / 2) := lt_min hm (by norm_num)
  have hstar_tendsto : Tendsto (fun n ↦ starNorm D (wSeq n - w₀)) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    have ha_sub : TendstoInMeasure μ (fun k ↦ aSeq (ns k)) atTop a := by
      rw [tendstoInMeasure_iff_norm] at ha_tendsto ⊢
      exact fun ε hε ↦ (ha_tendsto ε hε).comp hns
    obtain ⟨ms, hms_mono, ha_ae⟩ := ha_sub.exists_seq_tendsto_ae
    have hms_top : Tendsto ms atTop atTop := hms_mono.tendsto_atTop
    have hb_sub : TendstoInMeasure μ (fun j ↦ bSeq (ns (ms j))) atTop b := by
      rw [tendstoInMeasure_iff_norm] at hb_tendsto ⊢
      exact fun ε hε ↦ (hb_tendsto ε hε).comp (hns.comp hms_top)
    obtain ⟨ks, hks_mono, hb_ae⟩ := hb_sub.exists_seq_tendsto_ae
    have hks_top : Tendsto ks atTop atTop := hks_mono.tendsto_atTop
    let φ := fun j ↦ ms (ks j)
    have ha_ae' : ∀ᵐ x ∂μ, Tendsto (fun j ↦ aSeq (ns (φ j)) x) atTop (𝓝 (a x)) := by
      filter_upwards [ha_ae] with x hx
      exact hx.comp hks_top
    refine ⟨φ, ?_⟩
    have hg_int : Integrable (fun x ↦ ‖W1p.gradient w₀.ofLp.1 x‖ ^ 2) μ :=
      (Lp.memLp (W1p.gradient w₀.ofLp.1)).integrable_norm_pow (by norm_num)
    have hv_int : Integrable (fun x ↦ (W1p.value w₀.ofLp.1 x) ^ 2) μ := by
      have h := (Lp.memLp (W1p.value w₀.ofLp.1)).integrable_norm_pow (by norm_num)
      simpa only [Real.norm_eq_abs, sq_abs] using h
    have h_int_a : Tendsto (fun j ↦
        ∫ x in D.omega, |aSeq (ns (φ j)) x - a x| ^ 2 * ‖W1p.gradient w₀.ofLp.1 x‖ ^ 2)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ in (D.omega : Set (Amb E)), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (2 * M) ^ 2 * ‖W1p.gradient w₀.ofLp.1 x‖ ^ 2)
        (fun j ↦ (((haSeq_meas (ns (φ j))).sub ha_meas).norm.pow 2).mul
          hg_int.aestronglyMeasurable)
        (hg_int.const_mul ((2 * M) ^ 2))
        (fun j ↦ ?_)
        ?_
      · filter_upwards [haSeq_ub (ns (φ j)), ha_ub] with x hxj hx0
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hdiff : |aSeq (ns (φ j)) x - a x| ≤ 2 * M := by
          calc |aSeq (ns (φ j)) x - a x|
              ≤ |aSeq (ns (φ j)) x| + |a x| := abs_sub _ _
            _ ≤ M + M := add_le_add hxj hx0
            _ = 2 * M := by ring
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (sq_nonneg _)
      · filter_upwards [ha_ae'] with x hx
        have hsub : Tendsto (fun j ↦ aSeq (ns (φ j)) x - a x) atTop (𝓝 0) := by
          have h := hx.sub (tendsto_const_nhds (x := a x))
          rwa [sub_self] at h
        have hsq : Tendsto (fun j ↦ |aSeq (ns (φ j)) x - a x| ^ 2) atTop (𝓝 0) := by
          simpa using (hsub.norm.pow 2)
        simpa using hsq.mul_const (‖W1p.gradient w₀.ofLp.1 x‖ ^ 2)
    have h_int_b : Tendsto (fun j ↦
        ∫ x in D.omega, |bSeq (ns (φ j)) x - b x| ^ 2 * (W1p.value w₀.ofLp.1 x) ^ 2)
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∫ _ in (D.omega : Set (Amb E)), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_integral_of_dominated_convergence
        (fun x ↦ (2 * M) ^ 2 * (W1p.value w₀.ofLp.1 x) ^ 2)
        (fun j ↦ (((hbSeq_meas (ns (φ j))).sub hb_meas).norm.pow 2).mul
          hv_int.aestronglyMeasurable)
        (hv_int.const_mul ((2 * M) ^ 2))
        (fun j ↦ ?_)
        ?_
      · filter_upwards [hbSeq_ub (ns (φ j)), hb_ub] with x hxj hx0
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hdiff : |bSeq (ns (φ j)) x - b x| ≤ 2 * M := by
          calc |bSeq (ns (φ j)) x - b x|
              ≤ |bSeq (ns (φ j)) x| + |b x| := abs_sub _ _
            _ ≤ M + M := add_le_add hxj hx0
            _ = 2 * M := by ring
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (sq_nonneg _)
      · filter_upwards [hb_ae] with x hx
        have hsub : Tendsto (fun j ↦ bSeq (ns (φ j)) x - b x) atTop (𝓝 0) := by
          have h := hx.sub (tendsto_const_nhds (x := b x))
          rwa [sub_self] at h
        have hsq : Tendsto (fun j ↦ |bSeq (ns (φ j)) x - b x| ^ 2) atTop (𝓝 0) := by
          simpa using (hsub.norm.pow 2)
        simpa using hsq.mul_const ((W1p.value w₀.ofLp.1 x) ^ 2)
    have h_sqrt_a : Tendsto (fun j ↦
        √(∫ x in D.omega, |aSeq (ns (φ j)) x - a x| ^ 2 * ‖W1p.gradient w₀.ofLp.1 x‖ ^ 2))
        atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h_int_a
      rwa [Real.sqrt_zero] at h
    have h_sqrt_b : Tendsto (fun j ↦
        √(∫ x in D.omega, |bSeq (ns (φ j)) x - b x| ^ 2 * (W1p.value w₀.ofLp.1 x) ^ 2))
        atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp h_int_b
      rwa [Real.sqrt_zero] at h
    have h_rhs : Tendsto (fun j ↦ (min m (1 / 2))⁻¹ *
        (√(∫ x in D.omega, |aSeq (ns (φ j)) x - a x| ^ 2 * ‖W1p.gradient w₀.ofLp.1 x‖ ^ 2) +
          √(∫ x in D.omega, |bSeq (ns (φ j)) x - b x| ^ 2 * (W1p.value w₀.ofLp.1 x) ^ 2)))
        atTop (𝓝 0) := by
      simpa using (h_sqrt_a.add h_sqrt_b).const_mul (min m (1 / 2))⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
      (fun j ↦ starNorm_nonneg D _) (fun j ↦ ?_)
    have hsub_le := starNorm_measurementOp_sub_le D a b (aSeq (ns (φ j))) (bSeq (ns (φ j))) hm
      ha_meas hb_meas ha_lb hb_lb ha_ub hb_ub
      (haSeq_meas (ns (φ j))) (hbSeq_meas (ns (φ j)))
      (haSeq_lb (ns (φ j))) (hbSeq_lb (ns (φ j)))
      (haSeq_ub (ns (φ j))) (hbSeq_ub (ns (φ j))) F
    exact (le_inv_mul_iff₀ hmin_pos).mpr hsub_le
  refine ⟨hstar_tendsto, ?_⟩
  obtain ⟨_, C, _, hC, hnorm⟩ := lemma_3_2_norm_equiv D
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h_upper : Tendsto (fun n ↦ C * starNorm D (wSeq n - w₀)) atTop (𝓝 0) := by
    simpa using hstar_tendsto.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
    (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  calc ‖electrodeProj D (wSeq n) - electrodeProj D w₀‖
      = ‖electrodeProj D (wSeq n - w₀)‖ := by rw [← map_sub]
    _ = ‖(wSeq n - w₀).ofLp.2‖ := by rw [electrodeProj_apply]
    _ ≤ hNorm D (wSeq n - w₀) := norm_snd_le_hNorm D _
    _ ≤ C * starNorm D (wSeq n - w₀) := (hnorm _).2

end PerturbationAndContinuity

end

end Papers.arxiv_2404_11552

end
