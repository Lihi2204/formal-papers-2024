module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "On the convergence of Newton
   series and the asymptotics of finite differences", arXiv:2404.04288,
   https://arxiv.org/abs/2404.04288. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.Distribution
public import PaperLib.Analysis.Distribution.PointSupport
public import Papers.arxiv_2404_04288.FiniteDifferenceDefs

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Laplace Transform Regions, Lemma 1, and Distributional Singular Decompositions

Defines the function Laplace transform `laplaceFunc`, improper conditional Laplace integral
`laplaceCondIntegral`, convergence regions `laplaceCondConvSet` ($\mathcal{C}_L$) and
`laplaceAbsConvSet` ($\mathcal{A}_L$), establishes Lemma 1 expressing forward differences of
Laplace transforms as integrals, defines Dirac derivative distributions `diracDerivDist` and
locally integrable function distributions `funcDist`, proves reduction and uniqueness of
singular decompositions `funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1`, and defines the
canonical distributional Laplace transform `laplaceDistTransform`.

## Main declarations

- `Papers.arxiv_2404_04288.laplaceFunc`, `Papers.arxiv_2404_04288.laplaceCondIntegral`,
  `Papers.arxiv_2404_04288.laplaceCondConvSet`, `Papers.arxiv_2404_04288.laplaceAbsConvSet`:
  function Laplace transform and regions of conditional and absolute convergence.
- `Papers.arxiv_2404_04288.laplaceAbsConvSet_subset_condConvSet`,
  `Papers.arxiv_2404_04288.laplaceAbsConvSet_mono_re`,
  `Papers.arxiv_2404_04288.laplaceCondConvSet_add_pos`: monotonicity and half-plane properties.
- `Papers.arxiv_2404_04288.lemma1_forwardDiff_laplace_cond`,
  `Papers.arxiv_2404_04288.lemma1_forwardDiff_laplace_abs`: forward difference integral
  formulas for Laplace transforms (Lemma 1).
- `Papers.arxiv_2404_04288.diracDerivDist`, `Papers.arxiv_2404_04288.funcDist`,
  `Papers.arxiv_2404_04288.IsLaplaceSingularDecomp`: singular and regular distributions.
- `Papers.arxiv_2404_04288.exists_reduced_laplaceSingularDecomp`,
  `Papers.arxiv_2404_04288.laplaceSingularDecomp_unique`: canonical reduction and uniqueness.
- `Papers.arxiv_2404_04288.laplaceDistCondConvSet`,
  `Papers.arxiv_2404_04288.laplaceDistAbsConvSet`,
  `Papers.arxiv_2404_04288.laplaceDistTransform`,
  `Papers.arxiv_2404_04288.laplaceDistCondTransform`,
  `Papers.arxiv_2404_04288.laplaceDistTransform_eq_of_decomp`,
  `Papers.arxiv_2404_04288.laplaceDistAbsConvSet_eq_of_decomp`: invariant distributional
  Laplace transform and convergence regions.

## Source correspondence

In `manuscript.tex`:
- Definition 2 (`manuscript.tex:163-172`): `laplaceCondConvSet`, `laplaceAbsConvSet`,
  `laplaceFunc`, `laplaceCondIntegral`.
- Lemma 1 (`manuscript.tex:174-194`): `lemma1_forwardDiff_laplace_cond`,
  `lemma1_forwardDiff_laplace_abs`.
- Definition 3 (`manuscript.tex:198-200`): `diracDerivDist`.
- Theorem 1 setup (`manuscript.tex:211-222`): `IsLaplaceSingularDecomp`,
  `exists_reduced_laplaceSingularDecomp`, `laplaceSingularDecomp_unique`,
  `laplaceDistTransform`, `laplaceDistTransform_eq_of_decomp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_04288

open Complex Filter Finset MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

/-! ### Function Laplace transform and convergence regions -/

/-- The Lebesgue-integrable Laplace transform
$\mathcal{L}[g](z) = \int_0^\infty e^{-zt} g(t)\,dt$. -/
noncomputable def laplaceFunc (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * g t

lemma laplaceFunc_def (g : ℝ → ℂ) :
    laplaceFunc g =
      fun z ↦ ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * g t := (rfl)

@[simp, grind =]
lemma laplaceFunc_apply (g : ℝ → ℂ) (z : ℂ) :
    laplaceFunc g z = ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-z * (t : ℂ)) * g t := (rfl)

/-- The improper conditional Laplace integral $\lim_{R \to \infty} \int_0^R e^{-zt} g(t)\,dt$. -/
noncomputable def laplaceCondIntegral (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop
    (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-z * (t : ℂ)) * g t)

lemma laplaceCondIntegral_def (g : ℝ → ℂ) :
    laplaceCondIntegral g = fun z ↦ Filter.limUnder Filter.atTop
      (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-z * (t : ℂ)) * g t) := (rfl)

@[simp, grind =]
lemma laplaceCondIntegral_apply (g : ℝ → ℂ) (z : ℂ) :
    laplaceCondIntegral g z = Filter.limUnder Filter.atTop
      (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-z * (t : ℂ)) * g t) := (rfl)

/-- The Laplace region of conditional convergence $\mathcal{C}_L(g)$. -/
def laplaceCondConvSet (g : ℝ → ℂ) : Set ℂ :=
  {z : ℂ |
    (∀ R > (0 : ℝ),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Set.Ioc (0 : ℝ) R)) ∧
    ∃ L : ℂ,
      Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-z * (t : ℂ)) * g t)
        atTop (𝓝 L)}

lemma laplaceCondConvSet_def (g : ℝ → ℂ) :
    laplaceCondConvSet g = {z : ℂ |
      (∀ R > (0 : ℝ),
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Set.Ioc (0 : ℝ) R)) ∧
      ∃ L : ℂ,
        Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-z * (t : ℂ)) * g t)
          atTop (𝓝 L)} := (rfl)

@[simp, grind =]
lemma mem_laplaceCondConvSet_iff (g : ℝ → ℂ) (z : ℂ) :
    z ∈ laplaceCondConvSet g ↔
      (∀ R > (0 : ℝ),
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Set.Ioc (0 : ℝ) R)) ∧
      ∃ L : ℂ,
        Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-z * (t : ℂ)) * g t)
          atTop (𝓝 L) := Iff.rfl

/-- The Laplace region of absolute convergence $\mathcal{A}_L(g)$. -/
def laplaceAbsConvSet (g : ℝ → ℂ) : Set ℂ :=
  {z : ℂ | IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Set.Ioi (0 : ℝ))}

lemma laplaceAbsConvSet_def (g : ℝ → ℂ) :
    laplaceAbsConvSet g =
      {z : ℂ |
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Set.Ioi (0 : ℝ))} := (rfl)

@[simp, grind =]
lemma mem_laplaceAbsConvSet_iff (g : ℝ → ℂ) (z : ℂ) :
    z ∈ laplaceAbsConvSet g ↔
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t) (Set.Ioi (0 : ℝ)) :=
  Iff.rfl

lemma tendsto_laplaceCondIntegral_of_mem {g : ℝ → ℂ} {z : ℂ} (hz : z ∈ laplaceCondConvSet g) :
    Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-z * (t : ℂ)) * g t)
      atTop (𝓝 (laplaceCondIntegral g z)) := by
  obtain ⟨_, L, hL⟩ := (mem_laplaceCondConvSet_iff g z).mp hz
  rwa [laplaceCondIntegral_apply, hL.limUnder_eq]

private lemma tendsto_setIntegral_Ioc_of_integrableOn_Ioi {F : ℝ → ℂ}
    (hF : IntegrableOn F (Set.Ioi (0 : ℝ))) :
    Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, F t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), F t)) := by
  refine Tendsto.congr' ?_ (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hF tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact intervalIntegral.integral_of_le hR

/-- The region of absolute Laplace convergence is contained in the region of conditional
convergence. -/
theorem laplaceAbsConvSet_subset_condConvSet (g : ℝ → ℂ) :
    laplaceAbsConvSet g ⊆ laplaceCondConvSet g := fun z hz ↦ by
  rw [mem_laplaceAbsConvSet_iff] at hz; rw [mem_laplaceCondConvSet_iff]
  exact ⟨fun R _ ↦ hz.mono_set Set.Ioc_subset_Ioi_self,
    laplaceFunc g z, tendsto_setIntegral_Ioc_of_integrableOn_Ioi hz⟩

/-- On the region of absolute Laplace convergence, the improper conditional Laplace integral
equals the Lebesgue integral `laplaceFunc`. -/
theorem laplaceCondIntegral_eq_laplaceFunc_of_mem_abs {g : ℝ → ℂ} {z : ℂ}
    (hz : z ∈ laplaceAbsConvSet g) : laplaceCondIntegral g z = laplaceFunc g z := by
  rw [mem_laplaceAbsConvSet_iff] at hz
  exact (tendsto_setIntegral_Ioc_of_integrableOn_Ioi hz).limUnder_eq

/-- The region of absolute Laplace convergence is upward-closed with respect to real part. -/
theorem laplaceAbsConvSet_mono_re {g : ℝ → ℂ} {z w : ℂ}
    (hz : z ∈ laplaceAbsConvSet g) (hre : z.re ≤ w.re) : w ∈ laplaceAbsConvSet g := by
  rw [mem_laplaceAbsConvSet_iff] at hz ⊢
  have hz' : Integrable (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g t)
      (volume.restrict (Set.Ioi (0 : ℝ))) := hz
  have heq : (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * g t) =
      fun t : ℝ ↦ Complex.exp (-(w - z) * (t : ℂ)) * (Complex.exp (-z * (t : ℂ)) * g t) := by
    ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [heq]
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-(w - z) * (t : ℂ)) * (Complex.exp (-z * (t : ℂ)) * g t))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hz'.aestronglyMeasurable
  refine hz'.mono hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hnorm_exp : ‖Complex.exp (-(w - z) * (t : ℂ))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.ofReal_re,
      Complex.neg_im, Complex.sub_im, Complex.ofReal_im, mul_zero, sub_zero]
    nlinarith [(Set.mem_Ioi.mp ht).le]
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hnorm_exp

private lemma intervalIntegrable_indicator_Ioi_of_integrableOn_Ioc {F : ℝ → ℂ}
    (hF : ∀ R > (0 : ℝ), IntegrableOn F (Set.Ioc (0 : ℝ) R)) (a b : ℝ) :
    IntervalIntegrable ((Set.Ioi (0 : ℝ)).indicator F) volume a b := by
  rw [intervalIntegrable_iff]
  let R : ℝ := max 1 (max a b)
  have hsub : Set.uIoc a b ∩ Set.Ioi (0 : ℝ) ⊆ Set.Ioc (0 : ℝ) R := fun t ⟨ht1, ht2⟩ ↦ ⟨ht2, by
    rcases Set.mem_uIoc.mp ht1 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.trans ((le_max_right a b).trans (le_max_right 1 _))
    · exact h.trans ((le_max_left a b).trans (le_max_right 1 _))⟩
  rw [← MeasureTheory.integrable_indicator_iff measurableSet_uIoc]
  have hrewrite : (Set.uIoc a b).indicator ((Set.Ioi (0 : ℝ)).indicator F) =
      (Set.uIoc a b ∩ Set.Ioi (0 : ℝ)).indicator F := by
    ext t
    by_cases ht : t ∈ Set.uIoc a b <;> by_cases ht2 : t ∈ Set.Ioi (0 : ℝ) <;> simp [ht, ht2]
  rw [hrewrite,
    MeasureTheory.integrable_indicator_iff (measurableSet_uIoc.inter measurableSet_Ioi)]
  exact (hF R (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mono_set hsub

private lemma integral_Ioc_mul_cexp_eq_sub {w : ℂ} {t R : ℝ} (htR : t ≤ R) :
    ∫ s in Set.Ioc t R, w * Complex.exp (-w * (s : ℂ)) =
      Complex.exp (-w * (t : ℂ)) - Complex.exp (-w * (R : ℂ)) := by
  rw [← intervalIntegral.integral_of_le htR]
  have hderiv : ∀ s ∈ Set.uIcc t R,
      HasDerivAt (fun x : ℝ ↦ -Complex.exp (-w * (x : ℂ)))
        (w * Complex.exp (-w * (s : ℂ))) s := fun s _ ↦ by
    have hmul : HasDerivAt (fun x : ℝ ↦ -w * (x : ℂ)) (-w * (1 : ℂ)) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-w)
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-w * (x : ℂ)))
        (Complex.exp (-w * (s : ℂ)) * (-w)) s := by simpa [mul_one] using hmul.cexp
    simpa [mul_comm] using hexp.fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) t R)]
  ring

private lemma laplaceCondConvSet_add_re_pos {g : ℝ → ℂ} {z w : ℂ}
    (hz : z ∈ laplaceCondConvSet g) (hw : 0 < w.re) : z + w ∈ laplaceCondConvSet g := by
  rw [mem_laplaceCondConvSet_iff] at hz ⊢
  obtain ⟨hF_int, L, hL⟩ := hz
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-z * (t : ℂ)) * g t
  let G : ℝ → ℂ := fun R ↦ ∫ t in Set.Ioc (0 : ℝ) R, F t
  have hzw_eq : ∀ t : ℝ,
      Complex.exp (-(z + w) * (t : ℂ)) * g t = Complex.exp (-w * (t : ℂ)) * F t := fun t ↦ by
    dsimp only [F]; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hInt_Ioc : ∀ R > (0 : ℝ),
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-(z + w) * (t : ℂ)) * g t) (Set.Ioc (0 : ℝ) R) := by
    intro R hR
    simp_rw [hzw_eq]
    have hFR : Integrable F (volume.restrict (Set.Ioc (0 : ℝ) R)) := hF_int R hR
    refine hFR.mono ((Continuous.aestronglyMeasurable (by fun_prop)).mul hFR.aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnorm : ‖Complex.exp (-w * (t : ℂ))‖ ≤ 1 := by
      rw [Complex.norm_exp, Real.exp_le_one_iff]
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
        Complex.ofReal_im, mul_zero, sub_zero]
      nlinarith [ht.1]
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hnorm
  refine ⟨hInt_Ioc, ∫ s in Set.Ioi (0 : ℝ), w * Complex.exp (-w * (s : ℂ)) * G s, ?_⟩
  have hG_cont : Continuous (fun s : ℝ ↦ ∫ t in (0 : ℝ)..s, (Set.Ioi (0 : ℝ)).indicator F t) :=
    intervalIntegral.continuous_primitive
      (intervalIntegrable_indicator_Ioi_of_integrableOn_Ioc hF_int) 0
  have hG_eq : ∀ s ≥ (0 : ℝ), G s = ∫ t in (0 : ℝ)..s, (Set.Ioi (0 : ℝ)).indicator F t := by
    intro s hs; rw [intervalIntegral.integral_of_le hs]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
      rw [Set.indicator_of_mem (Set.mem_Ioi.mpr ht.1)]
  have hG_aesm : AEStronglyMeasurable G (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (hG_cont.continuousOn.congr fun s hs ↦ hG_eq s (Set.mem_Ioi.mp hs).le).aestronglyMeasurable
      measurableSet_Ioi
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hL 1 zero_lt_one
  let R₀ : ℝ := max 1 R₁
  let B : ℝ := max (‖L‖ + 1) (∫ t in Set.Ioc (0 : ℝ) R₀, ‖F t‖)
  have hG_bound : ∀ s ∈ Set.Ioi (0 : ℝ), ‖G s‖ ≤ B := fun s _ ↦ by
    by_cases hsR : R₀ ≤ s
    · have hdist : ‖G s - L‖ < 1 := by
        simpa [Complex.dist_eq, G, F] using hR₁ s ((le_max_right _ _).trans hsR)
      exact (show ‖G s‖ ≤ ‖L‖ + 1 by
        calc ‖G s‖ = ‖(G s - L) + L‖ := by ring_nf
          _ ≤ ‖G s - L‖ + ‖L‖ := norm_add_le _ _
          _ ≤ 1 + ‖L‖ := by linarith
          _ = ‖L‖ + 1 := add_comm _ _).trans (le_max_left _ _)
    · exact ((norm_integral_le_integral_norm _).trans (setIntegral_mono_set
        (hF_int R₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall (Set.Ioc_subset_Ioc_right (le_of_not_ge hsR))))).trans
        (le_max_right _ _)
  have htail_int : IntegrableOn (fun s : ℝ ↦ w * Complex.exp (-w * (s : ℂ)) * G s)
      (Set.Ioi (0 : ℝ)) := by
    have hexp_int : Integrable (fun s : ℝ ↦ (‖w‖ * B) * ‖Complex.exp (-w * (s : ℂ))‖)
        (volume.restrict (Set.Ioi (0 : ℝ))) :=
      ((integrableOn_exp_mul_complex_Ioi (a := -w) (by simpa using hw) 0).norm).const_mul _
    refine hexp_int.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hG_aesm) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    calc ‖w * Complex.exp (-w * (s : ℂ)) * G s‖
        = ‖w‖ * ‖Complex.exp (-w * (s : ℂ))‖ * ‖G s‖ := by simp
      _ ≤ ‖w‖ * ‖Complex.exp (-w * (s : ℂ))‖ * B := by gcongr; exact hG_bound s hs
      _ = ‖w‖ * B * ‖Complex.exp (-w * (s : ℂ))‖ := by ring
  have hfubini : ∀ R > (0 : ℝ),
      ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-(z + w) * (t : ℂ)) * g t =
        Complex.exp (-w * (R : ℂ)) * G R +
          ∫ s in Set.Ioc (0 : ℝ) R, w * Complex.exp (-w * (s : ℂ)) * G s := by
    intro R hR
    let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) R)
    have hμ_fin : IsFiniteMeasure μ := by
      refine ⟨?_⟩; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    let K : ℝ × ℝ → ℂ :=
      ({p : ℝ × ℝ | p.1 < p.2}).indicator (fun p ↦ F p.1 * (w * Complex.exp (-w * (p.2 : ℂ))))
    have hK_int : Integrable K (μ.prod μ) :=
      ((hF_int R hR).mul_prod (Continuous.integrableOn_Ioc
        (f := fun s : ℝ ↦ w * Complex.exp (-w * (s : ℂ))) (by fun_prop))).indicator
        (isOpen_lt continuous_fst continuous_snd).measurableSet
    have hswap := (integral_prod K hK_int).symm.trans (integral_prod_symm K hK_int)
    have hlhs : ∫ t, (∫ s, K (t, s) ∂μ) ∂μ =
        (∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-(z + w) * (t : ℂ)) * g t) -
          Complex.exp (-w * (R : ℂ)) * G R := by
      have hinner : Set.EqOn (fun t : ℝ ↦ ∫ s, K (t, s) ∂μ)
          (fun t : ℝ ↦ Complex.exp (-w * (t : ℂ)) * F t - Complex.exp (-w * (R : ℂ)) * F t)
          (Set.Ioc (0 : ℝ) R) := fun t ht ↦ by
        have hK_eq : (fun s : ℝ ↦ K (t, s)) =
            (Set.Ioi t).indicator (fun s ↦ F t * (w * Complex.exp (-w * (s : ℂ)))) := by
          ext s; by_cases hts : t < s <;> simp [K, hts]
        dsimp only; rw [hK_eq, integral_indicator measurableSet_Ioi]
        dsimp only [μ]; rw [Measure.restrict_restrict measurableSet_Ioi]
        have hinter : Set.Ioi t ∩ Set.Ioc (0 : ℝ) R = Set.Ioc t R := by
          ext s; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
          exact ⟨fun ⟨hts, _, hsR⟩ ↦ ⟨hts, hsR⟩, fun ⟨hts, hsR⟩ ↦ ⟨hts, ht.1.trans hts, hsR⟩⟩
        rw [hinter, integral_const_mul, integral_Ioc_mul_cexp_eq_sub ht.2]; ring
      dsimp only [μ] at hswap ⊢
      rw [setIntegral_congr_fun measurableSet_Ioc hinner,
        integral_sub ((hInt_Ioc R hR).congr_fun (fun t _ ↦ hzw_eq t) measurableSet_Ioc)
          ((hF_int R hR).const_mul _)]
      simp_rw [hzw_eq]; rw [integral_const_mul]
    have hrhs : ∫ s, (∫ t, K (t, s) ∂μ) ∂μ =
        ∫ s in Set.Ioc (0 : ℝ) R, w * Complex.exp (-w * (s : ℂ)) * G s :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        have hK_eq : (fun t : ℝ ↦ K (t, s)) =
            (Set.Iio s).indicator (fun t ↦ F t * (w * Complex.exp (-w * (s : ℂ)))) := by
          ext t; by_cases hts : t < s <;> simp [K, hts]
        rw [hK_eq, integral_indicator measurableSet_Iio]
        dsimp only [μ]; rw [Measure.restrict_restrict measurableSet_Iio]
        have hinter : Set.Iio s ∩ Set.Ioc (0 : ℝ) R = Set.Ioo (0 : ℝ) s := by
          ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
          exact ⟨fun ⟨hts, ht0, _⟩ ↦ ⟨ht0, hts⟩, fun ⟨ht0, hts⟩ ↦ ⟨hts, ht0, hts.le.trans hs.2⟩⟩
        rw [hinter, integral_mul_const, ← integral_Ioc_eq_integral_Ioo]; dsimp only [G]; ring
    rw [hlhs, hrhs] at hswap
    exact (sub_eq_iff_eq_add.mp hswap).trans (add_comm _ _)
  have hexp_tend : Tendsto (fun R : ℝ ↦ Complex.exp (-w * (R : ℂ))) atTop (𝓝 0) := by
    rw [Complex.tendsto_exp_nhds_zero_iff]
    have hre_fn : (fun R : ℝ ↦ (-w * (R : ℂ)).re) = fun R : ℝ ↦ (-w.re) * R := by
      ext R; simp [Complex.mul_re]
    rw [hre_fn]
    exact tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hw) tendsto_id
  have hsum_tend : Tendsto (fun R : ℝ ↦ Complex.exp (-w * (R : ℂ)) * G R +
      ∫ s in Set.Ioc (0 : ℝ) R, w * Complex.exp (-w * (s : ℂ)) * G s) atTop
      (𝓝 (0 * L + ∫ s in Set.Ioi (0 : ℝ), w * Complex.exp (-w * (s : ℂ)) * G s)) :=
    (hexp_tend.mul hL).add (tendsto_setIntegral_Ioc_of_integrableOn_Ioi htail_int)
  rw [zero_mul, zero_add] at hsum_tend
  refine Tendsto.congr' ?_ hsum_tend
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (hfubini R hR).symm

/-- Shifting $z \in \mathcal{C}_L(g)$ by a positive real $c > 0$ stays in $\mathcal{C}_L(g)$. -/
theorem laplaceCondConvSet_add_pos {g : ℝ → ℂ} {z : ℂ} {c : ℝ}
    (hz : z ∈ laplaceCondConvSet g) (hc : 0 < c) : z + (c : ℂ) ∈ laplaceCondConvSet g :=
  laplaceCondConvSet_add_re_pos hz (by simpa using hc)

/-! ### Congruence and linearity of function Laplace transforms -/

lemma laplaceAbsConvSet_congr_ae {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g₂) :
    laplaceAbsConvSet g₁ = laplaceAbsConvSet g₂ := by
  ext z; refine integrableOn_congr_fun_ae ?_; filter_upwards [h] with t ht; simp [ht]

lemma laplaceFunc_congr_ae {g₁ g₂ : ℝ → ℂ} (z : ℂ)
    (h : g₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g₂) : laplaceFunc g₁ z = laplaceFunc g₂ z := by
  simp only [laplaceFunc_apply]; refine integral_congr_ae ?_
  filter_upwards [h] with t ht; simp [ht]

lemma laplaceCondIntegral_congr_ae {g₁ g₂ : ℝ → ℂ} (z : ℂ)
    (h : g₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g₂) :
    laplaceCondIntegral g₁ z = laplaceCondIntegral g₂ z := by
  simp only [laplaceCondIntegral_apply]; congr 1; ext R
  refine integral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) h] with t ht
  simp [ht]

lemma laplaceCondConvSet_congr_ae {g₁ g₂ : ℝ → ℂ}
    (h : g₁ =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g₂) :
    laplaceCondConvSet g₁ = laplaceCondConvSet g₂ := by
  ext z
  have hIoc : ∀ R : ℝ,
      (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g₁ t) =ᵐ[volume.restrict (Set.Ioc (0 : ℝ) R)]
        fun t : ℝ ↦ Complex.exp (-z * (t : ℂ)) * g₂ t := fun R ↦ by
    filter_upwards [ae_mono (Measure.restrict_mono Set.Ioc_subset_Ioi_self le_rfl) h] with t ht
    simp [ht]
  have hint_eq : ∀ R : ℝ,
      ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-z * (t : ℂ)) * g₁ t =
        ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-z * (t : ℂ)) * g₂ t := fun R ↦
    integral_congr_ae (hIoc R)
  rw [mem_laplaceCondConvSet_iff, mem_laplaceCondConvSet_iff]
  simp_rw [hint_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun R hR ↦ Integrable.congr (h1 R hR) (hIoc R), h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun R hR ↦ Integrable.congr (h1 R hR) (hIoc R).symm, h2⟩⟩

lemma laplaceAbsConvSet_add {g₁ g₂ : ℝ → ℂ} {z : ℂ}
    (hz₁ : z ∈ laplaceAbsConvSet g₁) (hz₂ : z ∈ laplaceAbsConvSet g₂) :
    z ∈ laplaceAbsConvSet (g₁ + g₂) := by
  rw [mem_laplaceAbsConvSet_iff] at hz₁ hz₂ ⊢
  exact (hz₁.add hz₂).congr_fun (fun t _ ↦ by simp [mul_add]) measurableSet_Ioi

lemma laplaceFunc_add {g₁ g₂ : ℝ → ℂ} {z : ℂ}
    (hz₁ : z ∈ laplaceAbsConvSet g₁) (hz₂ : z ∈ laplaceAbsConvSet g₂) :
    laplaceFunc (g₁ + g₂) z = laplaceFunc g₁ z + laplaceFunc g₂ z := by
  rw [mem_laplaceAbsConvSet_iff] at hz₁ hz₂
  simp only [laplaceFunc_apply, Pi.add_apply, mul_add]
  exact integral_add hz₁ hz₂

lemma laplaceFunc_const_mul (c : ℂ) (g : ℝ → ℂ) (z : ℂ) :
    laplaceFunc (fun t ↦ c * g t) z = c * laplaceFunc g z := by
  simp only [laplaceFunc_apply, ← integral_const_mul]; congr 1; ext t; ring

/-! ### Lemma 1: Forward differences of Laplace transforms -/

private lemma exp_sub_one_pow_mul_exp (z : ℂ) (h t : ℝ) (n : ℕ) (g : ℝ → ℂ) :
    Complex.exp (-z * (t : ℂ)) * (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n * g t =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * (-1 : ℂ) ^ (n - k)) *
          (Complex.exp (-(z + (k : ℂ) * (h : ℂ)) * (t : ℂ)) * g t) := by
  have hpow : (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℂ) * Complex.exp (-(k : ℂ) * (h : ℂ) * (t : ℂ)) * (-1 : ℂ) ^ (n - k) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul]; ring_nf
  rw [hpow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hexp : Complex.exp (-z * (t : ℂ)) * Complex.exp (-(k : ℂ) * (h : ℂ) * (t : ℂ)) =
      Complex.exp (-(z + (k : ℂ) * (h : ℂ)) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (-z * (t : ℂ)) *
        ((n.choose k : ℂ) * Complex.exp (-(k : ℂ) * (h : ℂ) * (t : ℂ)) * (-1 : ℂ) ^ (n - k)) *
        g t
      = ((n.choose k : ℂ) * (-1 : ℂ) ^ (n - k)) *
          ((Complex.exp (-z * (t : ℂ)) *
            Complex.exp (-(k : ℂ) * (h : ℂ) * (t : ℂ))) * g t) := by ring
    _ = ((n.choose k : ℂ) * (-1 : ℂ) ^ (n - k)) *
          (Complex.exp (-(z + (k : ℂ) * (h : ℂ)) * (t : ℂ)) * g t) := by rw [hexp]

/-- Conditional Laplace integral representation of the $n$-th forward difference
$\Delta_h^n[f](z) = \lim_{R \to \infty} \int_0^R e^{-zt} (e^{-ht} - 1)^n g(t)\,dt$ for
$z \in \mathcal{C}_L(g)$ and $h > 0$. -/
theorem lemma1_forwardDiff_laplace_cond {g : ℝ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ w ∈ laplaceCondConvSet g, f w = laplaceCondIntegral g w)
    (n : ℕ) {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z ∈ laplaceCondConvSet g) :
    Tendsto (fun R : ℝ ↦
        ∫ t in Set.Ioc (0 : ℝ) R,
          Complex.exp (-z * (t : ℂ)) * (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n * g t)
      atTop (𝓝 (forwardDiff h n f z)) := by
  have hmem : ∀ k : ℕ, z + (k : ℂ) * (h : ℂ) ∈ laplaceCondConvSet g := fun k ↦ by
    rcases k with _ | k
    · simpa using hz
    · have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) * h := by positivity
      simpa [Nat.cast_add, Nat.cast_one, Complex.ofReal_mul] using
        laplaceCondConvSet_add_pos hz hk_pos
  have hsum_tend : Tendsto (fun R : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℂ) * (-1 : ℂ) ^ (n - k)) *
        ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-(z + (k : ℂ) * (h : ℂ)) * (t : ℂ)) * g t)
      atTop (𝓝 (forwardDiff h n f z)) := by
    rw [forwardDiff_eq_sum]
    have hlim : Tendsto (fun R : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℂ) * (-1 : ℂ) ^ (n - k)) *
            ∫ t in Set.Ioc (0 : ℝ) R,
              Complex.exp (-(z + (k : ℂ) * (h : ℂ)) * (t : ℂ)) * g t)
        atTop (𝓝 (∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℂ) * (-1 : ℂ) ^ (n - k)) *
            laplaceCondIntegral g (z + (k : ℂ) * (h : ℂ)))) :=
      tendsto_finsetSum (Finset.range (n + 1)) fun k _ ↦
        tendsto_const_nhds.mul (tendsto_laplaceCondIntegral_of_mem (hmem k))
    have hsum_eq : (∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℂ) * (-1 : ℂ) ^ (n - k)) *
            laplaceCondIntegral g (z + (k : ℂ) * (h : ℂ))) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℂ) * f (z + (k : ℂ) * (h : ℂ)) * (-1 : ℂ) ^ (n - k) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hf _ (hmem k)]; ring
    rwa [hsum_eq] at hlim
  refine Tendsto.congr' ?_ hsum_tend
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simp_rw [exp_sub_one_pow_mul_exp]
  rw [integral_finsetSum _ fun k _ ↦
    ((mem_laplaceCondConvSet_iff g _).mp (hmem k)).1 R hR |>.const_mul _]
  exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm

/-- Absolute Laplace integral representation of the $n$-th forward difference
$\Delta_h^n[f](z) = \int_0^\infty e^{-zt} (e^{-ht} - 1)^n g(t)\,dt$ for
$z \in \mathcal{A}_L(g)$ and $h \ge 0$. -/
theorem lemma1_forwardDiff_laplace_abs {g : ℝ → ℂ} {f : ℂ → ℂ}
    (hf : ∀ w ∈ laplaceAbsConvSet g, f w = laplaceFunc g w)
    (n : ℕ) {h : ℝ} (hh : 0 ≤ h) {z : ℂ} (hz : z ∈ laplaceAbsConvSet g) :
    IntegrableOn (fun t : ℝ ↦
      Complex.exp (-z * (t : ℂ)) * (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n * g t)
      (Set.Ioi (0 : ℝ)) ∧
    forwardDiff h n f z = ∫ t in Set.Ioi (0 : ℝ),
      Complex.exp (-z * (t : ℂ)) * (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n * g t := by
  have hmem : ∀ k : ℕ, z + (k : ℂ) * (h : ℂ) ∈ laplaceAbsConvSet g := fun k ↦ by
    refine laplaceAbsConvSet_mono_re hz ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.ofReal_re,
      Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero, le_add_iff_nonneg_right]
    positivity
  have hexpand : (fun t : ℝ ↦
      Complex.exp (-z * (t : ℂ)) * (Complex.exp (-(h : ℂ) * (t : ℂ)) - 1) ^ n * g t) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℂ) * (-1 : ℂ) ^ (n - k)) *
          (Complex.exp (-(z + (k : ℂ) * (h : ℂ)) * (t : ℂ)) * g t) :=
    funext fun t ↦ exp_sub_one_pow_mul_exp z h t n g
  have hint_term : ∀ k ∈ Finset.range (n + 1),
      IntegrableOn (fun t : ℝ ↦ ((n.choose k : ℂ) * (-1 : ℂ) ^ (n - k)) *
        (Complex.exp (-(z + (k : ℂ) * (h : ℂ)) * (t : ℂ)) * g t)) (Set.Ioi (0 : ℝ)) :=
    fun k _ ↦ ((mem_laplaceAbsConvSet_iff g _).mp (hmem k)).const_mul _
  refine ⟨?_, ?_⟩
  · rw [hexpand]; exact integrable_finsetSum _ hint_term
  · rw [hexpand, integral_finsetSum _ hint_term, forwardDiff_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, hf _ (hmem k), laplaceFunc_apply]; ring

/-! ### Distributions, singular decompositions, and uniqueness -/

/-- The $m$-th distributional derivative $\delta^{(m)}(t - a)$ in
$\mathcal{D}'(\mathbb{R}, \mathbb{C})$. -/
noncomputable def diracDerivDist (m : ℕ) (a : ℝ) : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  Distribution.deltaDerivSMul (Ω := (⊤ : Opens ℝ)) a m (1 : ℂ)

lemma diracDerivDist_def (m : ℕ) (a : ℝ) :
    diracDerivDist m a = Distribution.deltaDerivSMul (Ω := (⊤ : Opens ℝ)) a m (1 : ℂ) := (rfl)

@[simp, grind =]
lemma diracDerivDist_apply (m : ℕ) (a : ℝ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    diracDerivDist m a φ = (-1 : ℂ) ^ m * ((iteratedDeriv m (φ : ℝ → ℝ) a : ℝ) : ℂ) := by
  rw [diracDerivDist_def, Distribution.deltaDerivSMul_apply, Complex.real_smul, mul_one]
  push_cast; rfl

lemma smul_diracDerivDist_eq (b : ℂ) (m : ℕ) (a : ℝ) :
    b • diracDerivDist m a = Distribution.deltaDerivSMul (Ω := (⊤ : Opens ℝ)) a m b := by
  ext φ
  simp only [smul_apply, diracDerivDist_apply, Distribution.deltaDerivSMul_apply,
    Complex.real_smul, smul_eq_mul]
  push_cast; ring

/-- The regular distribution in $\mathcal{D}'(\mathbb{R}, \mathbb{C})$ induced by a locally
integrable function $m : \mathbb{R} \to \mathbb{C}$. -/
noncomputable def funcDist (m : ℝ → ℂ) : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  Distribution.ofFun (⊤ : Opens ℝ) m volume ⊤

lemma funcDist_def (m : ℝ → ℂ) :
    funcDist m = Distribution.ofFun (⊤ : Opens ℝ) m volume ⊤ := (rfl)

lemma funcDist_apply {m : ℝ → ℂ} (hm : LocallyIntegrable m) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    funcDist m φ = ∫ t : ℝ, (φ t : ℂ) * m t := by
  rw [funcDist_def, Distribution.ofFun_apply (hm.locallyIntegrableOn _)]
  simp [Complex.real_smul]

@[grind =]
lemma funcDist_apply_eq_ite (m : ℝ → ℂ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    funcDist m φ = @ite ℂ (LocallyIntegrable m) (Classical.propDecidable _)
      (∫ t : ℝ, (φ t : ℂ) * m t) 0 := by
  rw [funcDist_def, Distribution.ofFun_apply_eq_ite,
    show ((⊤ : Opens ℝ) : Set ℝ) = Set.univ from rfl, locallyIntegrableOn_univ]
  by_cases hm : LocallyIntegrable m <;> simp [hm, Complex.real_smul]

@[simp]
lemma funcDist_zero : funcDist (0 : ℝ → ℂ) = 0 := Distribution.ofFun_zero

lemma funcDist_add {m₁ m₂ : ℝ → ℂ} (hm₁ : LocallyIntegrable m₁) (hm₂ : LocallyIntegrable m₂) :
    funcDist (m₁ + m₂) = funcDist m₁ + funcDist m₂ :=
  Distribution.ofFun_add (hm₁.locallyIntegrableOn _) (hm₂.locallyIntegrableOn _)

lemma funcDist_sub {m₁ m₂ : ℝ → ℂ} (hm₁ : LocallyIntegrable m₁) (hm₂ : LocallyIntegrable m₂) :
    funcDist (m₁ - m₂) = funcDist m₁ - funcDist m₂ := by
  have hneg : funcDist (-m₂) = -funcDist m₂ := Distribution.ofFun_neg
  rw [sub_eq_add_neg, funcDist_add hm₁ hm₂.neg, hneg, sub_eq_add_neg]

lemma smul_funcDist (a : ℂ) (m : ℝ → ℂ) : a • funcDist m = funcDist (fun t ↦ a * m t) := by
  by_cases ha : a = 0
  · subst ha
    have hz : (fun t : ℝ ↦ (0 : ℂ) * m t) = (0 : ℝ → ℂ) := by ext; simp
    rw [hz, funcDist_zero, zero_smul]
  · by_cases hm : LocallyIntegrable m
    · have ham : LocallyIntegrable (fun t ↦ a * m t) := hm.smul a
      ext φ
      rw [smul_apply, funcDist_apply hm, funcDist_apply ham, ← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp [smul_eq_mul]; ring
    · have hnot : ¬ LocallyIntegrable (fun t ↦ a * m t) := fun ham ↦ by
        have heq : (fun t ↦ a⁻¹ * (a * m t)) = m := by ext t; field_simp [ha]
        exact hm (heq ▸ ham.smul a⁻¹)
      have h0 : funcDist m = 0 := by
        rw [funcDist_def]
        exact Distribution.ofFun_eq_zero (by simpa [locallyIntegrableOn_univ] using hm)
      have h1 : funcDist (fun t ↦ a * m t) = 0 := by
        rw [funcDist_def]
        exact Distribution.ofFun_eq_zero (by simpa [locallyIntegrableOn_univ] using hnot)
      rw [h0, h1, smul_zero]

lemma funcDist_congr_ae {m₁ m₂ : ℝ → ℂ} (h : m₁ =ᵐ[volume] m₂) : funcDist m₁ = funcDist m₂ := by
  rw [funcDist_def, funcDist_def]
  exact Distribution.ofFun_congr_ae (ae_mono Measure.restrict_le_self h)

/-- Predicate expressing that `T : 𝓓'((⊤ : Opens ℝ), ℂ)` is a finite linear combination of
locally integrable functions and Dirac derivatives $\delta^{(m)}(t - c)$ with $c \in A$. -/
def IsLaplaceSingularDecomp (A : Set ℝ) (T : 𝓓'((⊤ : Opens ℝ), ℂ)) : Prop :=
  ∃ (u : ℕ) (a : Fin u → ℂ) (g : Fin u → ℝ → ℂ) (_ : ∀ i, LocallyIntegrable (g i))
    (j : ℕ) (b : Fin j → ℂ) (m : Fin j → ℕ) (c : Fin j → ℝ) (_ : ∀ k, c k ∈ A),
    T = (∑ i, a i • funcDist (g i)) + (∑ k, b k • diracDerivDist (m k) (c k))

lemma isLaplaceSingularDecomp_iff (A : Set ℝ) (T : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    IsLaplaceSingularDecomp A T ↔
      ∃ (u : ℕ) (a : Fin u → ℂ) (g : Fin u → ℝ → ℂ) (_ : ∀ i, LocallyIntegrable (g i))
        (j : ℕ) (b : Fin j → ℂ) (m : Fin j → ℕ) (c : Fin j → ℝ) (_ : ∀ k, c k ∈ A),
        T = (∑ i, a i • funcDist (g i)) + (∑ k, b k • diracDerivDist (m k) (c k)) :=
  Iff.rfl

private lemma sum_smul_funcDist_eq {ι : Type*} (s : Finset ι) (a : ι → ℂ) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, LocallyIntegrable (g i)) :
    LocallyIntegrable (fun t ↦ ∑ i ∈ s, a i * g i t) ∧
      ∑ i ∈ s, a i • funcDist (g i) = funcDist (fun t ↦ ∑ i ∈ s, a i * g i t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨locallyIntegrable_zero, ?_⟩
    change 0 = funcDist (0 : ℝ → ℂ)
    rw [funcDist_zero]
  | insert i s hi ih =>
    have hi_loc : LocallyIntegrable (g i) := hg i (Finset.mem_insert_self i s)
    obtain ⟨hs_loc, hs_eq⟩ := ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    have hfi : LocallyIntegrable (fun t ↦ a i * g i t) := hi_loc.smul (a i)
    refine ⟨by simpa [Finset.sum_insert hi, Pi.add_def] using hfi.add hs_loc, ?_⟩
    rw [Finset.sum_insert hi, hs_eq, smul_funcDist, ← funcDist_add hfi hs_loc]
    congr 1; ext t; simp [Finset.sum_insert hi]

/-- Reduction of any singular-plus-regular decomposition to a canonical sum `funcDist m` plus
`∑ p ∈ s, b p • diracDerivDist p.2 p.1` indexed by a `Finset (ℝ × ℕ)`. -/
theorem exists_reduced_laplaceSingularDecomp {A : Set ℝ} {T : 𝓓'((⊤ : Opens ℝ), ℂ)}
    (hT : IsLaplaceSingularDecomp A T) :
    ∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ),
      LocallyIntegrable m ∧ (∀ p ∈ s, p.1 ∈ A) ∧
      T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1 := by
  classical
  rcases hT with ⟨u, a, g, hg, j, b, m, c, hc, rfl⟩
  obtain ⟨hm_loc, hm_eq⟩ := sum_smul_funcDist_eq Finset.univ a g fun i _ ↦ hg i
  let s : Finset (ℝ × ℕ) := Finset.univ.image fun k : Fin j ↦ (c k, m k)
  let b' : ℝ × ℕ → ℂ := fun p ↦ ∑ k : Fin j, if (c k, m k) = p then b k else 0
  refine ⟨fun t ↦ ∑ i : Fin u, a i * g i t, s, b', hm_loc, ?_, ?_⟩
  · intro p hp; rcases Finset.mem_image.mp hp with ⟨k, _, rfl⟩; exact hc k
  · rw [hm_eq]; congr 1; ext φ
    rw [sum_apply, sum_apply]
    have hterm : ∀ p : ℝ × ℕ, (b' p • diracDerivDist p.2 p.1) φ =
        ∑ k : Fin j, ((if (c k, m k) = p then b k else 0) • diracDerivDist p.2 p.1) φ :=
      fun p ↦ by simp only [smul_apply, smul_eq_mul, b', Finset.sum_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmem : (c k, m k) ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hif : ∀ p : ℝ × ℕ,
        ((if (c k, m k) = p then b k else 0) • diracDerivDist p.2 p.1) φ =
          if p = (c k, m k) then (b k • diracDerivDist (m k) (c k)) φ else 0 := fun p ↦ by
      by_cases hp : p = (c k, m k)
      · subst hp; simp
      · have hne : (c k, m k) ≠ p := Ne.symm hp
        simp [hp, hne]
    simp_rw [hif, Finset.sum_ite_eq', hmem, ite_true]

/-- A distribution written in reduced form `funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1`
with `LocallyIntegrable m` and singular points in `A` satisfies `IsLaplaceSingularDecomp A T`. -/
theorem isLaplaceSingularDecomp_of_reduced {A : Set ℝ} {T : 𝓓'((⊤ : Opens ℝ), ℂ)}
    {m : ℝ → ℂ} {s : Finset (ℝ × ℕ)} {b : ℝ × ℕ → ℂ}
    (hm : LocallyIntegrable m) (hs : ∀ p ∈ s, p.1 ∈ A)
    (hT : T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1) :
    IsLaplaceSingularDecomp A T := by
  let e : s ≃ Fin s.card := s.equivFin
  refine ⟨1, ![1], ![m], fun i ↦ by fin_cases i; exact hm, s.card,
    fun k ↦ b (e.symm k).1, fun k ↦ (e.symm k).1.2, fun k ↦ (e.symm k).1.1,
    fun k ↦ hs (e.symm k).1 (e.symm k).2, ?_⟩
  rw [hT]; congr 1
  · simp
  · refine Finset.sum_bij (fun p hp ↦ e ⟨p, hp⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun p₁ _ p₂ _ h ↦ Subtype.ext_iff.mp (e.injective h))
      (fun k _ ↦ ⟨(e.symm k).1, (e.symm k).2, by simp⟩) (fun p hp ↦ by simp)

/-- Uniqueness of the canonical decomposition
`T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1` for locally integrable `m`. -/
theorem laplaceSingularDecomp_unique
    {m₁ m₂ : ℝ → ℂ} (hm₁ : LocallyIntegrable m₁) (hm₂ : LocallyIntegrable m₂)
    {s₁ s₂ : Finset (ℝ × ℕ)} {b₁ b₂ : ℝ × ℕ → ℂ}
    (heq : funcDist m₁ + ∑ p ∈ s₁, b₁ p • diracDerivDist p.2 p.1 =
      funcDist m₂ + ∑ p ∈ s₂, b₂ p • diracDerivDist p.2 p.1) :
    m₁ =ᵐ[volume] m₂ ∧
      (∑ p ∈ s₁, b₁ p • diracDerivDist p.2 p.1 =
        ∑ p ∈ s₂, b₂ p • diracDerivDist p.2 p.1) ∧
      ∀ c : ℝ, ∀ k : ℕ,
        (if (c, k) ∈ s₁ then b₁ (c, k) else 0) = (if (c, k) ∈ s₂ then b₂ (c, k) else 0) := by
  classical
  let s : Finset (ℝ × ℕ) := s₁ ∪ s₂
  let d : ℝ × ℕ → ℂ := fun p ↦ (if p ∈ s₁ then b₁ p else 0) - (if p ∈ s₂ then b₂ p else 0)
  have hs₁ : ∑ p ∈ s₁, b₁ p • diracDerivDist p.2 p.1 =
      ∑ p ∈ s, (if p ∈ s₁ then b₁ p else 0) • diracDerivDist p.2 p.1 := by
    calc ∑ p ∈ s₁, b₁ p • diracDerivDist p.2 p.1
        = ∑ p ∈ s₁, (if p ∈ s₁ then b₁ p else 0) • diracDerivDist p.2 p.1 :=
          Finset.sum_congr rfl fun p hp ↦ by simp [hp]
      _ = ∑ p ∈ s, (if p ∈ s₁ then b₁ p else 0) • diracDerivDist p.2 p.1 :=
          Finset.sum_subset Finset.subset_union_left fun p _ hp ↦ by simp [hp, zero_smul]
  have hs₂ : ∑ p ∈ s₂, b₂ p • diracDerivDist p.2 p.1 =
      ∑ p ∈ s, (if p ∈ s₂ then b₂ p else 0) • diracDerivDist p.2 p.1 := by
    calc ∑ p ∈ s₂, b₂ p • diracDerivDist p.2 p.1
        = ∑ p ∈ s₂, (if p ∈ s₂ then b₂ p else 0) • diracDerivDist p.2 p.1 :=
          Finset.sum_congr rfl fun p hp ↦ by simp [hp]
      _ = ∑ p ∈ s, (if p ∈ s₂ then b₂ p else 0) • diracDerivDist p.2 p.1 :=
          Finset.sum_subset Finset.subset_union_right fun p _ hp ↦ by simp [hp, zero_smul]
  have hS_eq : (∑ p ∈ s₁, b₁ p • diracDerivDist p.2 p.1) -
      (∑ p ∈ s₂, b₂ p • diracDerivDist p.2 p.1) =
      ∑ p ∈ s, d p • diracDerivDist p.2 p.1 := by
    rw [hs₁, hs₂, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ext φ
    by_cases h1 : p ∈ s₁ <;> by_cases h2 : p ∈ s₂ <;>
      simp [h1, h2, d, sub_apply, smul_apply, sub_mul]
  have hzero : funcDist (m₁ - m₂) + ∑ p ∈ s, d p • diracDerivDist p.2 p.1 = 0 := by
    rw [funcDist_sub hm₁ hm₂, ← hS_eq]
    have h := sub_eq_zero.mpr heq; abel_nf at h ⊢; exact h
  let P : Finset ℝ := s.image Prod.fst
  let U : Set ℝ := (P : Set ℝ)ᶜ
  have hU_open : IsOpen U := P.finite_toSet.isClosed.isOpen_compl
  have hm_ae_U : ∀ᵐ x ∂volume, x ∈ U → (m₁ - m₂) x = 0 := by
    refine hU_open.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hm₁.sub hm₂).locallyIntegrableOn U) fun g hg_diff hg_supp hg_tsupp ↦ ?_
    let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨g, hg_diff, hg_supp, Set.subset_univ _⟩
    have hev : (funcDist (m₁ - m₂) + ∑ p ∈ s, d p • diracDerivDist p.2 p.1) φ = 0 := by
      rw [hzero]; rfl
    have hsing_zero : (∑ p ∈ s, d p • diracDerivDist p.2 p.1) φ = 0 := by
      rw [sum_apply]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      have hpU : p.1 ∉ tsupport g := fun hmem ↦ (hg_tsupp hmem) (Finset.mem_image_of_mem _ hp)
      have hg_nhds : g =ᶠ[𝓝 p.1] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport g)ᶜ, (isClosed_tsupport g).isOpen_compl.mem_nhds hpU,
          fun x hx ↦ image_eq_zero_of_notMem_tsupport hx⟩
      have hderiv : iteratedDeriv p.2 (φ : ℝ → ℝ) p.1 = 0 := by
        change iteratedDeriv p.2 g p.1 = 0; rw [hg_nhds.iteratedDeriv_eq]; simp
      simp [smul_apply, hderiv]
    rw [add_apply, hsing_zero, add_zero, funcDist_apply (hm₁.sub hm₂)] at hev
    simpa [φ, Complex.real_smul] using hev
  have hP_null : ∀ᵐ x ∂volume, x ∈ U := compl_mem_ae_iff.mpr (P.finite_toSet.measure_zero volume)
  have hm_ae : m₁ =ᵐ[volume] m₂ := by
    filter_upwards [hm_ae_U, hP_null] with x hx1 hx2
    exact sub_eq_zero.mp (hx1 hx2)
  have hfunc_eq : funcDist m₁ = funcDist m₂ := funcDist_congr_ae hm_ae
  have hsing_eq : ∑ p ∈ s₁, b₁ p • diracDerivDist p.2 p.1 =
      ∑ p ∈ s₂, b₂ p • diracDerivDist p.2 p.1 := by
    rw [hfunc_eq] at heq; exact add_left_cancel heq
  have hS_zero : ∑ p ∈ s, d p • diracDerivDist p.2 p.1 = 0 := by rw [← hS_eq, hsing_eq, sub_self]
  refine ⟨hm_ae, hsing_eq, fun c k ↦ ?_⟩
  rw [← sub_eq_zero]
  change d (c, k) = 0
  by_cases hc : c ∈ P
  · let Q : Finset ℝ := P.erase c
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp Q.finite_toSet.isClosed.isOpen_compl c
      (by simp [Q])
    let Ω₀ : Opens ℝ := ⟨Metric.ball c r, Metric.isOpen_ball⟩
    have hcΩ : c ∈ Ω₀ := Metric.mem_ball_self hr
    let N : ℕ := max k (s.sup Prod.snd)
    have hsum_Ω₀ : ∑ j ∈ Finset.range (N + 1),
        (Distribution.deltaDerivSMul (Ω := Ω₀) c j (d (c, j)) : 𝓓'(Ω₀, ℂ)) = 0 := by
      ext φ₀
      let φ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨φ₀, φ₀.contDiff, φ₀.hasCompactSupport, Set.subset_univ _⟩
      have hSφ : (∑ p ∈ s, d p • diracDerivDist p.2 p.1) φ = 0 := by rw [hS_zero]; rfl
      rw [sum_apply] at hSφ
      have hterm_eq : ∀ p : ℝ × ℕ,
          (d p • diracDerivDist p.2 p.1) φ =
            Distribution.deltaDerivSMul (Ω := Ω₀) p.1 p.2 (d p) φ₀ := fun p ↦ by
        simp only [smul_apply, diracDerivDist_apply, Distribution.deltaDerivSMul_apply,
          Complex.real_smul, smul_eq_mul]
        change d p * ((-1 : ℂ) ^ p.2 * ((iteratedDeriv p.2 (φ₀ : ℝ → ℝ) p.1 : ℝ) : ℂ)) =
          (((-1 : ℝ) ^ p.2 * iteratedDeriv p.2 (φ₀ : ℝ → ℝ) p.1 : ℝ) : ℂ) * d p
        push_cast; ring
      simp_rw [hterm_eq] at hSφ
      have hdrop : ∀ p ∈ s, p.1 ≠ c →
          Distribution.deltaDerivSMul (Ω := Ω₀) p.1 p.2 (d p) φ₀ = 0 := fun p hp hpne ↦ by
        have hpΩ : p.1 ∉ Ω₀ := fun hmem ↦
          hball hmem (Finset.mem_erase.mpr ⟨hpne, Finset.mem_image_of_mem _ hp⟩)
        rw [Distribution.deltaDerivSMul_eq_zero_of_notMem hpΩ]; rfl
      have hfilter : ∑ p ∈ s, Distribution.deltaDerivSMul (Ω := Ω₀) p.1 p.2 (d p) φ₀ =
          ∑ p ∈ s.filter (fun p ↦ p.1 = c),
            Distribution.deltaDerivSMul (Ω := Ω₀) p.1 p.2 (d p) φ₀ := by
        rw [← Finset.sum_filter_add_sum_filter_not s (fun p ↦ p.1 = c)]
        have h0 : ∑ p ∈ s.filter (fun p ↦ ¬ p.1 = c),
            Distribution.deltaDerivSMul (Ω := Ω₀) p.1 p.2 (d p) φ₀ = 0 :=
          Finset.sum_eq_zero fun p hp ↦
            hdrop p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
        rw [h0, add_zero]
      let f : ℕ → ℂ := fun j ↦ Distribution.deltaDerivSMul (Ω := Ω₀) c j (d (c, j)) φ₀
      have hinj : ∀ j ∈ (s.filter (fun p ↦ p.1 = c)).image Prod.snd,
          j ∈ Finset.range (N + 1) := fun j hj ↦ by
        rcases Finset.mem_image.mp hj with ⟨p, hp, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          ((Finset.le_sup (f := Prod.snd) (Finset.mem_filter.mp hp).1).trans (le_max_right _ _)))
      have himg : ∑ p ∈ s.filter (fun p ↦ p.1 = c),
            Distribution.deltaDerivSMul (Ω := Ω₀) p.1 p.2 (d p) φ₀ =
          ∑ j ∈ (s.filter (fun p ↦ p.1 = c)).image Prod.snd, f j := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun p hp ↦ ?_
          dsimp only [f]; rw [← (Finset.mem_filter.mp hp).2]
        · intro p₁ hp₁ p₂ hp₂ h12
          exact Prod.ext
            ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h12
      rw [hfilter, himg] at hSφ
      have hsub : (∑ j ∈ (s.filter (fun p ↦ p.1 = c)).image Prod.snd, f j) =
          ∑ j ∈ Finset.range (N + 1), f j := Finset.sum_subset hinj fun j _ hj_not ↦ by
        have hnotin : (c, j) ∉ s := fun hmem ↦
          hj_not (Finset.mem_image.mpr ⟨(c, j), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
        have h1 : (c, j) ∉ s₁ := fun h ↦ hnotin (Finset.mem_union_left _ h)
        have h2 : (c, j) ∉ s₂ := fun h ↦ hnotin (Finset.mem_union_right _ h)
        have hd0 : d (c, j) = 0 := by simp [d, h1, h2]
        simp [f, hd0]
      rw [hsub] at hSφ; simpa [f] using hSφ
    exact Distribution.eq_zero_of_sum_deltaDerivSMul_eq_zero hcΩ hsum_Ω₀ (le_max_left k _)
  · have hnot1 : (c, k) ∉ s₁ :=
      fun h1 ↦ hc (Finset.mem_image.mpr ⟨(c, k), Finset.mem_union_left _ h1, rfl⟩)
    have hnot2 : (c, k) ∉ s₂ :=
      fun h2 ↦ hc (Finset.mem_image.mpr ⟨(c, k), Finset.mem_union_right _ h2, rfl⟩)
    simp [d, hnot1, hnot2]

/-! ### Canonical distributional Laplace transform and regions -/

/-- The Laplace region of conditional convergence $\mathcal{C}_L(T)$ of a distribution $T$. -/
def laplaceDistCondConvSet (T : 𝓓'((⊤ : Opens ℝ), ℂ)) : Set ℂ :=
  {z : ℂ | ∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ), LocallyIntegrable m ∧
    T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1 ∧ z ∈ laplaceCondConvSet m}

lemma laplaceDistCondConvSet_def (T : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    laplaceDistCondConvSet T = {z : ℂ | ∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ),
      LocallyIntegrable m ∧ T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1 ∧
      z ∈ laplaceCondConvSet m} := (rfl)

lemma mem_laplaceDistCondConvSet_iff (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (z : ℂ) :
    z ∈ laplaceDistCondConvSet T ↔
      ∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ), LocallyIntegrable m ∧
        T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1 ∧ z ∈ laplaceCondConvSet m :=
  Iff.rfl

/-- The Laplace region of absolute convergence $\mathcal{A}_L(T)$ of a distribution $T$. -/
def laplaceDistAbsConvSet (T : 𝓓'((⊤ : Opens ℝ), ℂ)) : Set ℂ :=
  {z : ℂ | ∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ), LocallyIntegrable m ∧
    T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1 ∧ z ∈ laplaceAbsConvSet m}

lemma laplaceDistAbsConvSet_def (T : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    laplaceDistAbsConvSet T = {z : ℂ | ∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ),
      LocallyIntegrable m ∧ T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1 ∧
      z ∈ laplaceAbsConvSet m} := (rfl)

lemma mem_laplaceDistAbsConvSet_iff (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (z : ℂ) :
    z ∈ laplaceDistAbsConvSet T ↔
      ∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ), LocallyIntegrable m ∧
        T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1 ∧ z ∈ laplaceAbsConvSet m :=
  Iff.rfl

/-- The canonical distributional Laplace transform $\mathcal{L}[T](z)$ (defined via any reduced
singular decomposition `T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1`, and `0` if none
exists). -/
noncomputable def laplaceDistTransform (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (z : ℂ) : ℂ :=
  @dite ℂ (∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ),
      LocallyIntegrable m ∧ T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1)
    (Classical.propDecidable _)
    (fun h ↦ laplaceFunc h.choose z + ∑ p ∈ h.choose_spec.choose,
      h.choose_spec.choose_spec.choose p * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2)
    (fun _ ↦ 0)

lemma laplaceDistTransform_def (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (z : ℂ) :
    laplaceDistTransform T z =
      @dite ℂ (∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ),
          LocallyIntegrable m ∧ T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1)
        (Classical.propDecidable _)
        (fun h ↦ laplaceFunc h.choose z + ∑ p ∈ h.choose_spec.choose,
          h.choose_spec.choose_spec.choose p * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2)
        (fun _ ↦ 0) := (rfl)

/-- The canonical conditional distributional Laplace transform of $T$, using
`laplaceCondIntegral` for the regular part. -/
noncomputable def laplaceDistCondTransform (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (z : ℂ) : ℂ :=
  @dite ℂ (∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ),
      LocallyIntegrable m ∧ T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1)
    (Classical.propDecidable _)
    (fun h ↦ laplaceCondIntegral h.choose z + ∑ p ∈ h.choose_spec.choose,
      h.choose_spec.choose_spec.choose p * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2)
    (fun _ ↦ 0)

lemma laplaceDistCondTransform_def (T : 𝓓'((⊤ : Opens ℝ), ℂ)) (z : ℂ) :
    laplaceDistCondTransform T z =
      @dite ℂ (∃ (m : ℝ → ℂ) (s : Finset (ℝ × ℕ)) (b : ℝ × ℕ → ℂ),
          LocallyIntegrable m ∧ T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1)
        (Classical.propDecidable _)
        (fun h ↦ laplaceCondIntegral h.choose z + ∑ p ∈ h.choose_spec.choose,
          h.choose_spec.choose_spec.choose p * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2)
        (fun _ ↦ 0) := (rfl)

private lemma sum_sing_laplace_eq_of_coeff_eq (z : ℂ)
    {s₁ s₂ : Finset (ℝ × ℕ)} {b₁ b₂ : ℝ × ℕ → ℂ}
    (hcoeff : ∀ c : ℝ, ∀ k : ℕ,
      (if (c, k) ∈ s₁ then b₁ (c, k) else 0) = (if (c, k) ∈ s₂ then b₂ (c, k) else 0)) :
    ∑ p ∈ s₁, b₁ p * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2 =
      ∑ p ∈ s₂, b₂ p * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2 := by
  classical
  let u : Finset (ℝ × ℕ) := s₁ ∪ s₂
  have h1 : ∑ p ∈ s₁, b₁ p * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2 =
      ∑ p ∈ u, (if p ∈ s₁ then b₁ p else 0) * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2 :=
    (Finset.sum_congr rfl fun p hp ↦ by simp [hp]).trans
      (Finset.sum_subset Finset.subset_union_left fun p _ hp ↦ by simp [hp])
  have h2 : ∑ p ∈ s₂, b₂ p * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2 =
      ∑ p ∈ u, (if p ∈ s₂ then b₂ p else 0) * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2 :=
    (Finset.sum_congr rfl fun p hp ↦ by simp [hp]).trans
      (Finset.sum_subset Finset.subset_union_right fun p _ hp ↦ by simp [hp])
  rw [h1, h2]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [hcoeff p.1 p.2]

/-- Evaluation of `laplaceDistTransform` on any reduced singular-plus-regular decomposition. -/
theorem laplaceDistTransform_eq_of_decomp {T : 𝓓'((⊤ : Opens ℝ), ℂ)}
    {m : ℝ → ℂ} {s : Finset (ℝ × ℕ)} {b : ℝ × ℕ → ℂ} (hm : LocallyIntegrable m)
    (hT : T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1) (z : ℂ) :
    laplaceDistTransform T z =
      laplaceFunc m z + ∑ p ∈ s, b p * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2 := by
  have hex : ∃ (m' : ℝ → ℂ) (s' : Finset (ℝ × ℕ)) (b' : ℝ × ℕ → ℂ),
      LocallyIntegrable m' ∧ T = funcDist m' + ∑ p ∈ s', b' p • diracDerivDist p.2 p.1 :=
    ⟨m, s, b, hm, hT⟩
  rw [laplaceDistTransform_def, dite_eq_left hex]
  obtain ⟨hmae, _, hcoeff⟩ := laplaceSingularDecomp_unique
    hex.choose_spec.choose_spec.choose_spec.1 hm
    (hex.choose_spec.choose_spec.choose_spec.2.symm.trans hT)
  rw [laplaceFunc_congr_ae z (ae_mono Measure.restrict_le_self hmae),
    sum_sing_laplace_eq_of_coeff_eq z hcoeff]

/-- Evaluation of `laplaceDistCondTransform` on any reduced decomposition. -/
theorem laplaceDistCondTransform_eq_of_decomp {T : 𝓓'((⊤ : Opens ℝ), ℂ)}
    {m : ℝ → ℂ} {s : Finset (ℝ × ℕ)} {b : ℝ × ℕ → ℂ} (hm : LocallyIntegrable m)
    (hT : T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1) (z : ℂ) :
    laplaceDistCondTransform T z =
      laplaceCondIntegral m z + ∑ p ∈ s, b p * Complex.exp (-(p.1 : ℂ) * z) * z ^ p.2 := by
  have hex : ∃ (m' : ℝ → ℂ) (s' : Finset (ℝ × ℕ)) (b' : ℝ × ℕ → ℂ),
      LocallyIntegrable m' ∧ T = funcDist m' + ∑ p ∈ s', b' p • diracDerivDist p.2 p.1 :=
    ⟨m, s, b, hm, hT⟩
  rw [laplaceDistCondTransform_def, dite_eq_left hex]
  obtain ⟨hmae, _, hcoeff⟩ := laplaceSingularDecomp_unique
    hex.choose_spec.choose_spec.choose_spec.1 hm
    (hex.choose_spec.choose_spec.choose_spec.2.symm.trans hT)
  rw [laplaceCondIntegral_congr_ae z (ae_mono Measure.restrict_le_self hmae),
    sum_sing_laplace_eq_of_coeff_eq z hcoeff]

/-- Invariance of `laplaceDistAbsConvSet` under any reduced singular decomposition. -/
theorem laplaceDistAbsConvSet_eq_of_decomp {T : 𝓓'((⊤ : Opens ℝ), ℂ)}
    {m : ℝ → ℂ} {s : Finset (ℝ × ℕ)} {b : ℝ × ℕ → ℂ} (hm : LocallyIntegrable m)
    (hT : T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1) :
    laplaceDistAbsConvSet T = laplaceAbsConvSet m := by
  ext z; rw [mem_laplaceDistAbsConvSet_iff]
  refine ⟨fun ⟨m', s', b', hm', hT', hz⟩ ↦ ?_, fun hz ↦ ⟨m, s, b, hm, hT, hz⟩⟩
  obtain ⟨hmae, _, _⟩ := laplaceSingularDecomp_unique hm' hm (hT'.symm.trans hT)
  rwa [← laplaceAbsConvSet_congr_ae (ae_mono Measure.restrict_le_self hmae)]

/-- Invariance of `laplaceDistCondConvSet` under any reduced singular decomposition. -/
theorem laplaceDistCondConvSet_eq_of_decomp {T : 𝓓'((⊤ : Opens ℝ), ℂ)}
    {m : ℝ → ℂ} {s : Finset (ℝ × ℕ)} {b : ℝ × ℕ → ℂ} (hm : LocallyIntegrable m)
    (hT : T = funcDist m + ∑ p ∈ s, b p • diracDerivDist p.2 p.1) :
    laplaceDistCondConvSet T = laplaceCondConvSet m := by
  ext z; rw [mem_laplaceDistCondConvSet_iff]
  refine ⟨fun ⟨m', s', b', hm', hT', hz⟩ ↦ ?_, fun hz ↦ ⟨m, s, b, hm, hT, hz⟩⟩
  obtain ⟨hmae, _, _⟩ := laplaceSingularDecomp_unique hm' hm (hT'.symm.trans hT)
  rwa [← laplaceCondConvSet_congr_ae (ae_mono Measure.restrict_le_self hmae)]

/-- Absolute distributional Laplace convergence implies conditional convergence. -/
theorem laplaceDistAbsConvSet_subset_condConvSet (T : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    laplaceDistAbsConvSet T ⊆ laplaceDistCondConvSet T := fun _ ⟨m, s, b, hm, hT, hz⟩ ↦
  ⟨m, s, b, hm, hT, laplaceAbsConvSet_subset_condConvSet m hz⟩

/-- On $\mathcal{A}_L(T)$, `laplaceDistCondTransform` equals `laplaceDistTransform`. -/
theorem laplaceDistCondTransform_eq_laplaceDistTransform_of_mem_abs
    {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {z : ℂ} (hz : z ∈ laplaceDistAbsConvSet T) :
    laplaceDistCondTransform T z = laplaceDistTransform T z := by
  rcases hz with ⟨m, s, b, hm, hT, hzm⟩
  rw [laplaceDistCondTransform_eq_of_decomp hm hT, laplaceDistTransform_eq_of_decomp hm hT,
    laplaceCondIntegral_eq_laplaceFunc_of_mem_abs hzm]

/-- The distributional region of absolute convergence $\mathcal{A}_L(T)$ is right half-plane
upward-closed. -/
theorem laplaceDistAbsConvSet_mono_re {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {z w : ℂ}
    (hz : z ∈ laplaceDistAbsConvSet T) (hre : z.re ≤ w.re) : w ∈ laplaceDistAbsConvSet T := by
  rcases hz with ⟨m, s, b, hm, hT, hzm⟩
  exact ⟨m, s, b, hm, hT, laplaceAbsConvSet_mono_re hzm hre⟩

/-- Shifting a point in $\mathcal{C}_L(T)$ by `c > 0` stays in $\mathcal{C}_L(T)$. -/
theorem laplaceDistCondConvSet_add_pos {T : 𝓓'((⊤ : Opens ℝ), ℂ)} {z : ℂ} {c : ℝ}
    (hz : z ∈ laplaceDistCondConvSet T) (hc : 0 < c) :
    z + (c : ℂ) ∈ laplaceDistCondConvSet T := by
  rcases hz with ⟨m, s, b, hm, hT, hzm⟩
  exact ⟨m, s, b, hm, hT, laplaceCondConvSet_add_pos hzm hc⟩

/-- Distributional Laplace transform of a regular distribution `funcDist m`. -/
theorem laplaceDistTransform_funcDist {m : ℝ → ℂ} (hm : LocallyIntegrable m) (z : ℂ) :
    laplaceDistTransform (funcDist m) z = laplaceFunc m z := by
  have h := laplaceDistTransform_eq_of_decomp (T := funcDist m) hm (s := ∅) (b := 0) (by simp) z
  simpa using h

/-- Absolute Laplace convergence set of a regular distribution `funcDist m`. -/
theorem laplaceDistAbsConvSet_funcDist {m : ℝ → ℂ} (hm : LocallyIntegrable m) :
    laplaceDistAbsConvSet (funcDist m) = laplaceAbsConvSet m :=
  laplaceDistAbsConvSet_eq_of_decomp (T := funcDist m) hm (s := ∅) (b := 0) (by simp)

/-- Distributional Laplace transform of `diracDerivDist k a` equals $e^{-az} z^k$. -/
theorem laplaceDistTransform_diracDerivDist (k : ℕ) (a : ℝ) (z : ℂ) :
    laplaceDistTransform (diracDerivDist k a) z = Complex.exp (-(a : ℂ) * z) * z ^ k := by
  have h := laplaceDistTransform_eq_of_decomp (T := diracDerivDist k a)
    (m := 0) locallyIntegrable_zero (s := {(a, k)}) (b := fun _ ↦ 1) (by simp) z
  simpa using h

/-- The distributional Laplace transform of `diracDerivDist k a` converges absolutely on all of
$\mathbb{C}$. -/
theorem laplaceDistAbsConvSet_diracDerivDist (k : ℕ) (a : ℝ) :
    laplaceDistAbsConvSet (diracDerivDist k a) = Set.univ := by
  have h := laplaceDistAbsConvSet_eq_of_decomp (T := diracDerivDist k a)
    (m := 0) locallyIntegrable_zero (s := {(a, k)}) (b := fun _ ↦ 1) (by simp)
  rw [h]; ext z; simp [mem_laplaceAbsConvSet_iff]

end Papers.arxiv_2404_04288
