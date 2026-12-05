module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davor Dragicevic, Masakazu Onitsuka,
   "$(L^p, L^q)$ Hyers-Ulam stability", arXiv:2409.14108, https://arxiv.org/abs/2409.14108.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Core Definitions and Preliminaries for $(L^p, L^q)$ Hyers–Ulam Stability

This module defines the half-line Lebesgue measure, linear ODE evolution families on $[0, \infty)$,
linear and semilinear solution predicates, exponential dichotomies, contractions, and expansions,
$(L^p, L^q)$ Hyers–Ulam stability and its constants, Young's conjugate exponent and exponential
kernel norms, variation-of-constants formulas, and basic exponential-kernel $L^r$ calculations.

## Main declarations

- `Papers.arxiv_2409_14108.halfLineVol`: Lebesgue measure restricted to $[0, \infty)$.
- `Papers.arxiv_2409_14108.evolFamily`: evolution family $T(t, s)$ on $[0, \infty)$ for
  $x' = A(t) x$, constructed from `Dynamics.linearODEEvol`.
- `Papers.arxiv_2409_14108.IsLinearSol`, `Papers.arxiv_2409_14108.IsSemilinearSol`,
  `Papers.arxiv_2409_14108.IsC1OnHalfLine`: solution and $C^1$ regularity predicates on
  $[0, \infty)$, with variation-of-constants formulas.
- `Papers.arxiv_2409_14108.HasLinearExpDichotomyWith`,
  `Papers.arxiv_2409_14108.HasLinearExpDichotomy`,
  `Papers.arxiv_2409_14108.HasExpContraction`, `Papers.arxiv_2409_14108.HasExpExpansion`:
  exponential dichotomy, contraction, and expansion for $x' = A(t) x$, together with bridges to
  `Dynamics.HasContMuDichotomyOnWith`.
- `Papers.arxiv_2409_14108.IsHUSConstant`, `Papers.arxiv_2409_14108.IsHUSConstantDiff`,
  `Papers.arxiv_2409_14108.HasLpqHyersUlamStability`: $(L^p, L^q)$ Hyers–Ulam stability and
  HUS constants.
- `Papers.arxiv_2409_14108.youngExp`, `Papers.arxiv_2409_14108.expKernelNorm`: Young exponent
  $r \in [1, \infty]$ satisfying $p^{-1} + 1 = q^{-1} + r^{-1}$ and $(\lambda r)^{-1/r}$.

## Source correspondence

Corresponds to Section 2 (`Preliminaries`, Definition 1 and Definition 2 `\label{pqhus}`) and the
setup of Section 3 of `arXiv:2409.14108`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2409_14108

/-! ### 1. Half-line Lebesgue measure and `Lᵖ` helpers -/

section HalfLineMeasure

/-- Lebesgue measure restricted to the non-negative half-line `[0, ∞)`. -/
noncomputable def halfLineVol : Measure ℝ := volume.restrict (Ici (0 : ℝ))

lemma halfLineVol_def : halfLineVol = volume.restrict (Ici (0 : ℝ)) := rfl

lemma halfLineVol_ae_nonneg : ∀ᵐ t ∂halfLineVol, (0 : ℝ) ≤ t :=
  ae_restrict_mem measurableSet_Ici

lemma eLpNorm_indicator_Ici_eq {E : Type*} [NormedAddCommGroup E] (g : ℝ → E) (p : ℝ≥0∞) :
    eLpNorm (Set.indicator (Ici (0 : ℝ)) g) p volume = eLpNorm g p halfLineVol :=
  eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici.nullMeasurableSet

lemma memLp_halfLineVol_iff_indicator {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {p : ℝ≥0∞} :
    MemLp g p halfLineVol ↔ MemLp (Set.indicator (Ici (0 : ℝ)) g) p volume :=
  (memLp_indicator_iff_restrict measurableSet_Ici.nullMeasurableSet).symm

lemma integrableOn_Icc_of_memLp_halfLineVol {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {q : ℝ≥0∞} (hq : 1 ≤ q) (hg : MemLp g q halfLineVol) (a b : ℝ) (ha : 0 ≤ a) :
    IntegrableOn g (Icc a b) volume := by
  have hsub : Icc a b ⊆ Ici (0 : ℝ) := fun _ ht ↦ ha.trans ht.1
  have hg_sub : MemLp g q (volume.restrict (Icc a b)) :=
    hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  exact memLp_one_iff_integrable.mp (hg_sub.mono_exponent hq)

lemma intervalIntegrable_of_memLp_halfLineVol {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {q : ℝ≥0∞} (hq : 1 ≤ q) (hg : MemLp g q halfLineVol) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    IntervalIntegrable g volume a b := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (integrableOn_Icc_of_memLp_halfLineVol hq hg a b ha)
  · exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).2
      (integrableOn_Icc_of_memLp_halfLineVol hq hg b a hb)).symm

lemma integrableOn_Icc_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ → E →L[ℝ] F} {g : ℝ → E} {a b : ℝ}
    (hL : ContinuousOn L (Icc a b)) (hg : IntegrableOn g (Icc a b) volume) :
    IntegrableOn (fun r ↦ L r (g r)) (Icc a b) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  have hmeas : AEStronglyMeasurable (fun r ↦ L r (g r)) (volume.restrict (Icc a b)) :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂
      (hL.aestronglyMeasurable measurableSet_Icc) hg.aestronglyMeasurable
  refine (hg.norm.const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
  exact ((L r).le_opNorm (g r)).trans
    (mul_le_mul_of_nonneg_right ((hC r hr).trans (le_max_left C 0)) (norm_nonneg _))

lemma intervalIntegrable_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : ℝ → E →L[ℝ] F} {g : ℝ → E} {a b : ℝ}
    (hL : ContinuousOn L (uIcc a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun r ↦ L r (g r)) volume a b := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hL
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hg ⊢
    exact integrableOn_Icc_clm_apply hL hg
  · rw [uIcc_of_ge hba] at hL
    have hg' := (intervalIntegrable_iff_integrableOn_Icc_of_le hba).1 hg.symm
    exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hba).2
      (integrableOn_Icc_clm_apply hL hg')).symm

end HalfLineMeasure

/-! ### 2. Evolution family and solution predicates -/

section EvolutionBasic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The linear ODE evolution family $T(t, s)$ on $[0, \infty)$ associated to $x' = A(t) x$,
constructed by extending `A` continuously to `ℝ` via `τ ↦ A (max τ 0)` and applying
`Dynamics.linearODEEvol`. -/
noncomputable def evolFamily (A : ℝ → X →L[ℝ] X) (t s : ℝ) : X →L[ℝ] X :=
  Dynamics.linearODEEvol (fun τ ↦ A (max τ 0)) t s

lemma evolFamily_def (A : ℝ → X →L[ℝ] X) (t s : ℝ) :
    evolFamily A t s = Dynamics.linearODEEvol (fun τ ↦ A (max τ 0)) t s := rfl

private lemma continuous_max_zero_comp {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) :
    Continuous (fun τ : ℝ ↦ A (max τ 0)) :=
  hA.comp_continuous (continuous_id.max continuous_const) fun τ ↦ le_max_right τ 0

/-- A function `x : ℝ → X` is a classical solution of `x'(t) = A(t) x(t)` on `[0, ∞)`. -/
def IsLinearSol (A : ℝ → X →L[ℝ] X) (x : ℝ → X) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt x (A t (x t)) (Ici 0) t

lemma isLinearSol_def (A : ℝ → X →L[ℝ] X) (x : ℝ → X) :
    IsLinearSol A x = ∀ t ≥ 0, HasDerivWithinAt x (A t (x t)) (Ici 0) t := rfl

@[simp, grind =]
lemma isLinearSol_iff {A : ℝ → X →L[ℝ] X} {x : ℝ → X} :
    IsLinearSol A x ↔ ∀ t ≥ 0, HasDerivWithinAt x (A t (x t)) (Ici 0) t := Iff.rfl

lemma IsLinearSol.zero (A : ℝ → X →L[ℝ] X) : IsLinearSol A 0 := fun t _ ↦ by
  simpa [Pi.zero_def] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : X)

lemma IsLinearSol.add {A : ℝ → X →L[ℝ] X} {x y : ℝ → X} (hx : IsLinearSol A x)
    (hy : IsLinearSol A y) : IsLinearSol A (x + y) := fun t ht ↦ by
  simpa using (hx t ht).add (hy t ht)

lemma IsLinearSol.sub {A : ℝ → X →L[ℝ] X} {x y : ℝ → X} (hx : IsLinearSol A x)
    (hy : IsLinearSol A y) : IsLinearSol A (x - y) := fun t ht ↦ by
  simpa using (hx t ht).sub (hy t ht)

/-- A function `x : ℝ → X` is a classical solution of `x'(t) = A(t) x(t) + f(t, x(t))`
on `[0, ∞)`. -/
def IsSemilinearSol (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (x : ℝ → X) : Prop :=
  ∀ t ≥ 0, HasDerivWithinAt x (A t (x t) + f t (x t)) (Ici 0) t

lemma isSemilinearSol_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (x : ℝ → X) :
    IsSemilinearSol A f x =
      ∀ t ≥ 0, HasDerivWithinAt x (A t (x t) + f t (x t)) (Ici 0) t := rfl

@[simp, grind =]
lemma isSemilinearSol_iff {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {x : ℝ → X} :
    IsSemilinearSol A f x ↔
      ∀ t ≥ 0, HasDerivWithinAt x (A t (x t) + f t (x t)) (Ici 0) t := Iff.rfl

lemma isSemilinearSol_zero_iff {A : ℝ → X →L[ℝ] X} {x : ℝ → X} :
    IsSemilinearSol A (fun _ _ ↦ 0) x ↔ IsLinearSol A x := by
  simp [isSemilinearSol_iff, isLinearSol_iff]

/-- `y : ℝ → X` is continuously differentiable on `[0, ∞)`. -/
def IsC1OnHalfLine (y : ℝ → X) : Prop :=
  DifferentiableOn ℝ y (Ici 0) ∧ ContinuousOn (derivWithin y (Ici 0)) (Ici 0)

lemma isC1OnHalfLine_def (y : ℝ → X) :
    IsC1OnHalfLine y =
      (DifferentiableOn ℝ y (Ici 0) ∧ ContinuousOn (derivWithin y (Ici 0)) (Ici 0)) := rfl

@[simp, grind =]
lemma isC1OnHalfLine_iff {y : ℝ → X} :
    IsC1OnHalfLine y ↔
      DifferentiableOn ℝ y (Ici 0) ∧ ContinuousOn (derivWithin y (Ici 0)) (Ici 0) := Iff.rfl

lemma IsC1OnHalfLine.of_contDiffOn {y : ℝ → X} (hy : ContDiffOn ℝ 1 y (Ici 0)) :
    IsC1OnHalfLine y :=
  ⟨hy.differentiableOn one_ne_zero, hy.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl⟩

lemma IsC1OnHalfLine.hasDerivWithinAt {y : ℝ → X} (hy : IsC1OnHalfLine y) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt y (derivWithin y (Ici 0) t) (Ici 0) t :=
  (hy.1 t ht).hasDerivWithinAt

lemma IsSemilinearSol.isC1OnHalfLine {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    (hA : ContinuousOn A (Ici 0)) (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    {x : ℝ → X} (hx : IsSemilinearSol A f x) :
    IsC1OnHalfLine x := by
  have hdiff : DifferentiableOn ℝ x (Ici 0) := fun t ht ↦ (hx t ht).differentiableWithinAt
  have hcont_x : ContinuousOn x (Ici 0) := hdiff.continuousOn
  have hderiv_eq : EqOn (derivWithin x (Ici 0)) (fun t ↦ A t (x t) + f t (x t)) (Ici 0) :=
    fun t ht ↦ (hx t ht).derivWithin ((uniqueDiffOn_Ici 0) t ht)
  have hcont_rhs : ContinuousOn (fun t ↦ A t (x t) + f t (x t)) (Ici 0) := by
    refine (hA.clm_apply hcont_x).add ?_
    exact hf.comp (continuousOn_id.prodMk hcont_x) fun t ht ↦ ⟨ht, trivial⟩
  exact ⟨hdiff, hcont_rhs.congr hderiv_eq⟩

lemma IsLinearSol.isC1OnHalfLine {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {x : ℝ → X} (hx : IsLinearSol A x) :
    IsC1OnHalfLine x :=
  (isSemilinearSol_zero_iff.mpr hx).isC1OnHalfLine hA continuousOn_const

end EvolutionBasic

section EvolutionComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma isLinearODEEvol_evolFamily {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) :
    Dynamics.IsLinearODEEvol (fun τ ↦ A (max τ 0)) (evolFamily A) :=
  Dynamics.isLinearODEEvol_linearODEEvol (continuous_max_zero_comp hA)

@[simp]
lemma evolFamily_self (A : ℝ → X →L[ℝ] X) (hA : ContinuousOn A (Ici 0)) (t : ℝ) :
    evolFamily A t t = ContinuousLinearMap.id ℝ X :=
  (isLinearODEEvol_evolFamily hA).diag t

lemma evolFamily_comp {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (t s r : ℝ) :
    (evolFamily A t s).comp (evolFamily A s r) = evolFamily A t r :=
  (isLinearODEEvol_evolFamily hA).comp (continuous_max_zero_comp hA) t s r

@[simp]
lemma evolFamily_comp_apply {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (t s r : ℝ)
    (v : X) :
    evolFamily A t s (evolFamily A s r v) = evolFamily A t r v :=
  (isLinearODEEvol_evolFamily hA).comp_apply (continuous_max_zero_comp hA) t s r v

@[simp]
lemma evolFamily_comp_symm {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (t s : ℝ) :
    (evolFamily A t s).comp (evolFamily A s t) = ContinuousLinearMap.id ℝ X :=
  (isLinearODEEvol_evolFamily hA).comp_symm (continuous_max_zero_comp hA) t s

lemma evolFamily_comp_symm_apply {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (t s : ℝ)
    (v : X) :
    evolFamily A t s (evolFamily A s t v) = v :=
  (isLinearODEEvol_evolFamily hA).comp_symm_apply (continuous_max_zero_comp hA) t s v

lemma evolFamily_hasDerivAt_fst {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) (s : ℝ) :
    HasDerivAt (fun τ ↦ evolFamily A τ s) ((A t).comp (evolFamily A t s)) t := by
  have hd := (isLinearODEEvol_evolFamily hA).hasDerivAt_fst t s
  simpa only [max_eq_left ht] using hd

lemma evolFamily_hasDerivAt_snd {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (t : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun σ ↦ evolFamily A t σ) (-((evolFamily A t s).comp (A s))) s := by
  have hd := (isLinearODEEvol_evolFamily hA).hasDerivAt_snd (continuous_max_zero_comp hA) t s
  simpa only [max_eq_left hs] using hd

lemma evolFamily_continuous_fst {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (s : ℝ)
    (v : X) :
    Continuous (fun t ↦ evolFamily A t s v) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (((isLinearODEEvol_evolFamily hA).hasDerivAt_fst t s).clm_apply
    (hasDerivAt_const t v)).continuousAt

lemma evolFamily_continuous_snd {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (t : ℝ)
    (v : X) :
    Continuous (fun s ↦ evolFamily A t s v) := by
  rw [continuous_iff_continuousAt]
  intro s
  exact (((isLinearODEEvol_evolFamily hA).hasDerivAt_snd
    (continuous_max_zero_comp hA) t s).clm_apply (hasDerivAt_const s v)).continuousAt

lemma evolFamily_continuous_op_fst {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (s : ℝ) :
    Continuous (fun t ↦ evolFamily A t s) :=
  continuous_iff_continuousAt.mpr fun t ↦
    ((isLinearODEEvol_evolFamily hA).hasDerivAt_fst t s).continuousAt

lemma evolFamily_continuous_op_snd {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (t : ℝ) :
    Continuous (fun s ↦ evolFamily A t s) :=
  continuous_iff_continuousAt.mpr fun s ↦
    ((isLinearODEEvol_evolFamily hA).hasDerivAt_snd (continuous_max_zero_comp hA) t s).continuousAt

lemma evolFamily_isHalfLineEvolutionFamily {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) :
    Dynamics.IsHalfLineEvolutionFamily (evolFamily A) := by
  have hw :=
    (isLinearODEEvol_evolFamily hA).isWholeLineEvolutionFamily (continuous_max_zero_comp hA)
  exact ⟨fun t _ ↦ hw.1 t (mem_univ t),
    fun t _ s _ r _ hrs hst ↦ hw.2.1 t (mem_univ t) s (mem_univ s) r (mem_univ r) hrs hst,
    fun s _ v ↦ (hw.2.2 s (mem_univ s) v).mono fun _ ht ↦ ⟨mem_univ _, ht.2⟩⟩

lemma evolFamily_norm_le_exp_Icc {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {b M : ℝ} (hM : ∀ r ∈ Icc 0 b, ‖A r‖ ≤ M) {t s : ℝ}
    (ht : t ∈ Icc 0 b) (hs : s ∈ Icc 0 b) :
    ‖evolFamily A t s‖ ≤ Real.exp (M * |t - s|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _) fun x ↦ ?_
  let u : ℝ → X := fun τ ↦ evolFamily A τ s x
  have hu_diff : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt u (A τ (u τ)) τ := fun τ hτ ↦ by
    simpa only [u, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (evolFamily_hasDerivAt_fst hA hτ s).clm_apply (hasDerivAt_const τ x)
  have hu_cont : Continuous u := evolFamily_continuous_fst hA s x
  have hbd : ∀ τ ∈ Icc 0 b, ‖A τ (u τ)‖ ≤ M * ‖u τ‖ := fun τ hτ ↦
    ((A τ).le_opNorm (u τ)).trans (mul_le_mul_of_nonneg_right (hM τ hτ) (norm_nonneg _))
  rcases le_total s t with hst | hts
  · have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := u) (f' := fun τ ↦ A τ (u τ))
      (δ := ‖x‖) (K := M) (ε := 0) (a := s) (b := t) hu_cont.continuousOn
      (fun τ hτ ↦ (hu_diff τ (hs.1.trans hτ.1)).hasDerivWithinAt)
      (by simp [u, evolFamily_self A hA s])
      (fun τ hτ ↦ by simpa only [add_zero] using hbd τ ⟨hs.1.trans hτ.1, hτ.2.le.trans ht.2⟩)
      t ⟨hst, le_rfl⟩
    rw [gronwallBound_ε0, mul_comm ‖x‖] at hg
    rwa [abs_of_nonneg (sub_nonneg.mpr hst)]
  · have hrev : ∀ τ ∈ Ico (-s) (-t),
        HasDerivWithinAt (fun r ↦ u (-r)) (-A (-τ) (u (-τ))) (Ici τ) τ := fun τ hτ ↦ by
      have hτ0 : 0 ≤ -τ := ht.1.trans (le_neg.mp hτ.2.le)
      simpa only [Function.comp_def, neg_smul, one_smul] using
        ((hu_diff (-τ) hτ0).scomp τ (hasDerivAt_neg τ)).hasDerivWithinAt
    have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun r ↦ u (-r))
      (f' := fun r ↦ -A (-r) (u (-r))) (δ := ‖x‖) (K := M) (ε := 0) (a := -s) (b := -t)
      (hu_cont.comp continuous_neg).continuousOn hrev
      (by simp [u, evolFamily_self A hA s])
      (fun τ hτ ↦ by
        have hmem : -τ ∈ Icc 0 b :=
          ⟨ht.1.trans (le_neg.mp hτ.2.le), (neg_le.mp hτ.1).trans hs.2⟩
        simpa only [norm_neg, add_zero] using hbd (-τ) hmem)
      (-t) ⟨neg_le_neg hts, le_rfl⟩
    rw [gronwallBound_ε0, neg_neg, sub_neg_eq_add, neg_add_eq_sub, mul_comm ‖x‖] at hg
    rwa [abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]

lemma isLinearSol_evolFamily {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0)) (s : ℝ) (v : X) :
    IsLinearSol A (fun t ↦ evolFamily A t s v) := fun t ht ↦
  ((evolFamily_hasDerivAt_fst hA ht s).clm_apply
    (hasDerivAt_const t v)).hasDerivWithinAt.congr_deriv (by simp)

lemma IsLinearSol.eq_evolFamily {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {x : ℝ → X} (hx : IsLinearSol A x) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    x t = evolFamily A t s (x s) := by
  let v : ℝ → X := fun r ↦ evolFamily A 0 r (x r)
  have hv : ∀ r ∈ Ici (0 : ℝ), HasDerivWithinAt v 0 (Ici 0) r := by
    intro r hr
    have hd1 : HasDerivWithinAt (fun σ ↦ evolFamily A 0 σ)
        (-((evolFamily A 0 r).comp (A r))) (Ici 0) r :=
      (evolFamily_hasDerivAt_snd hA 0 hr).hasDerivWithinAt
    have hd2 := hx r hr
    simpa [v, neg_add_eq_sub, sub_self] using hd1.clm_apply hd2
  have hv_diff : DifferentiableOn ℝ v (Ici 0) :=
    fun r hr ↦ (hv r hr).differentiableWithinAt
  have hv_zero : ∀ r ∈ Ici (0 : ℝ), fderivWithin ℝ v (Ici 0) r = 0 := fun r hr ↦ by
    have hf := (hv r hr).hasFDerivWithinAt
    rw [hf.fderivWithin ((uniqueDiffOn_Ici (0 : ℝ)) r hr)]
    ext; simp
  have hconst := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero hv_diff hv_zero hs ht
  calc x t = evolFamily A t 0 (v t) :=
        (evolFamily_comp_symm_apply hA t 0 (x t)).symm
    _ = evolFamily A t 0 (v s) := by rw [← hconst]
    _ = evolFamily A t s (x s) := evolFamily_comp_apply hA t 0 s (x s)

lemma variationOfConstants_eq {A : ℝ → X →L[ℝ] X} (hA : ContinuousOn A (Ici 0))
    {y : ℝ → X} (hy : DifferentiableOn ℝ y (Ici 0))
    (hint : ∀ b ≥ 0, IntervalIntegrable (fun r ↦ derivWithin y (Ici 0) r - A r (y r)) volume 0 b)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    y t - evolFamily A t s (y s) =
      ∫ r in s..t, evolFamily A t r (derivWithin y (Ici 0) r - A r (y r)) := by
  let v : ℝ → X := fun r ↦ evolFamily A 0 r (y r)
  let g : ℝ → X := fun r ↦ derivWithin y (Ici 0) r - A r (y r)
  have hsub : uIcc s t ⊆ Ici (0 : ℝ) := fun z hz ↦
    (le_min hs ht).trans (mem_uIcc.mp hz |>.elim
      (fun h ↦ (min_le_left s t).trans h.1) (fun h ↦ (min_le_right s t).trans h.1))
  have hcont_v : ContinuousOn v (uIcc s t) :=
    (evolFamily_continuous_op_snd hA 0).continuousOn.clm_apply (hy.continuousOn.mono hsub)
  have hderiv_v : ∀ r ∈ Ioo (min s t) (max s t),
      HasDerivWithinAt v (evolFamily A 0 r (g r)) (Ioi r) r := by
    intro r hr
    have hr_pos : 0 < r := (le_min hs ht).trans_lt hr.1
    have hd1 := evolFamily_hasDerivAt_snd hA 0 hr_pos.le
    have hd2 : HasDerivAt y (derivWithin y (Ici 0) r) r :=
      (hy r hr_pos.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hr_pos)
    have h12 : HasDerivAt v (evolFamily A 0 r (g r)) r :=
      (hd1.clm_apply hd2).congr_deriv (by
        simp only [g, neg_apply, ContinuousLinearMap.comp_apply, map_add, map_neg,
          add_comm, sub_eq_add_neg])
    exact h12.hasDerivWithinAt
  have hint_g : IntervalIntegrable g volume s t := (hint s hs).symm.trans (hint t ht)
  have hint_vg : IntervalIntegrable (fun r ↦ evolFamily A 0 r (g r)) volume s t :=
    intervalIntegrable_clm_apply (evolFamily_continuous_op_snd hA 0).continuousOn hint_g
  have hftc : ∫ r in s..t, evolFamily A 0 r (g r) = v t - v s :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont_v hderiv_v hint_vg
  calc y t - evolFamily A t s (y s)
      = evolFamily A t 0 (v t - v s) := by
          simp only [v, map_sub, evolFamily_comp_symm_apply hA, evolFamily_comp_apply hA]
    _ = evolFamily A t 0 (∫ r in s..t, evolFamily A 0 r (g r)) := by rw [← hftc]
    _ = ∫ r in s..t, evolFamily A t 0 (evolFamily A 0 r (g r)) :=
          (ContinuousLinearMap.intervalIntegral_comp_comm (evolFamily A t 0) hint_vg).symm
    _ = ∫ r in s..t, evolFamily A t r (g r) := by
          refine intervalIntegral.integral_congr fun r _ ↦ ?_
          exact evolFamily_comp_apply hA t 0 r (g r)

end EvolutionComplete

/-! ### 3. Exponential dichotomy, contraction, and expansion -/

section ExponentialDichotomyBasic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exponential dichotomy with explicit projections `P`, constant `D > 0`, and exponent
`lam > 0` for `x' = A(t) x` on `[0, ∞)`. -/
def HasLinearExpDichotomyWith (A : ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (D lam : ℝ) : Prop :=
  0 < D ∧ 0 < lam ∧
    (∀ t ≥ 0, (P t).comp (P t) = P t) ∧
    (∀ t ≥ 0, ∀ s ≥ 0, (evolFamily A t s).comp (P s) = (P t).comp (evolFamily A t s)) ∧
    (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
      ‖(evolFamily A t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s))) ∧
    (∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
      ‖(evolFamily A t s).comp (ContinuousLinearMap.id ℝ X - P s)‖ ≤
        D * Real.exp (-lam * (s - t)))

lemma hasLinearExpDichotomyWith_def (A : ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (D lam : ℝ) :
    HasLinearExpDichotomyWith A P D lam =
      (0 < D ∧ 0 < lam ∧
        (∀ t ≥ 0, (P t).comp (P t) = P t) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, (evolFamily A t s).comp (P s) = (P t).comp (evolFamily A t s)) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
          ‖(evolFamily A t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s))) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
          ‖(evolFamily A t s).comp (ContinuousLinearMap.id ℝ X - P s)‖ ≤
            D * Real.exp (-lam * (s - t)))) := rfl

@[simp, grind =]
lemma hasLinearExpDichotomyWith_iff {A : ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {D lam : ℝ} :
    HasLinearExpDichotomyWith A P D lam ↔
      0 < D ∧ 0 < lam ∧
        (∀ t ≥ 0, (P t).comp (P t) = P t) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, (evolFamily A t s).comp (P s) = (P t).comp (evolFamily A t s)) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
          ‖(evolFamily A t s).comp (P s)‖ ≤ D * Real.exp (-lam * (t - s))) ∧
        (∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
          ‖(evolFamily A t s).comp (ContinuousLinearMap.id ℝ X - P s)‖ ≤
            D * Real.exp (-lam * (s - t))) := Iff.rfl

/-- `x' = A(t) x` admits an exponential dichotomy on `[0, ∞)`. -/
def HasLinearExpDichotomy (A : ℝ → X →L[ℝ] X) : Prop :=
  ∃ (P : ℝ → X →L[ℝ] X) (D lam : ℝ), HasLinearExpDichotomyWith A P D lam

lemma hasLinearExpDichotomy_def (A : ℝ → X →L[ℝ] X) :
    HasLinearExpDichotomy A =
      ∃ (P : ℝ → X →L[ℝ] X) (D lam : ℝ), HasLinearExpDichotomyWith A P D lam := rfl

@[simp, grind =]
lemma hasLinearExpDichotomy_iff {A : ℝ → X →L[ℝ] X} :
    HasLinearExpDichotomy A ↔
      ∃ (P : ℝ → X →L[ℝ] X) (D lam : ℝ), HasLinearExpDichotomyWith A P D lam := Iff.rfl

/-- Exponential contraction (`P(t) = Id`) with constants `D, lam > 0` on `[0, ∞)`. -/
def HasExpContractionWith (A : ℝ → X →L[ℝ] X) (D lam : ℝ) : Prop :=
  HasLinearExpDichotomyWith A (fun _ ↦ ContinuousLinearMap.id ℝ X) D lam

lemma hasExpContractionWith_def (A : ℝ → X →L[ℝ] X) (D lam : ℝ) :
    HasExpContractionWith A D lam =
      HasLinearExpDichotomyWith A (fun _ ↦ ContinuousLinearMap.id ℝ X) D lam := rfl

@[simp, grind =]
lemma hasExpContractionWith_iff {A : ℝ → X →L[ℝ] X} {D lam : ℝ} :
    HasExpContractionWith A D lam ↔
      0 < D ∧ 0 < lam ∧ ∀ t ≥ 0, ∀ s ≥ 0, s ≤ t →
        ‖evolFamily A t s‖ ≤ D * Real.exp (-lam * (t - s)) := by
  simp only [HasExpContractionWith, hasLinearExpDichotomyWith_iff, ContinuousLinearMap.id_comp,
    ContinuousLinearMap.comp_id, sub_self, ContinuousLinearMap.comp_zero, norm_zero]
  refine ⟨fun ⟨hD, hlam, _, _, hfwd, _⟩ ↦ ⟨hD, hlam, hfwd⟩, fun ⟨hD, hlam, hfwd⟩ ↦
    ⟨hD, hlam, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, hfwd, fun _ _ _ _ _ ↦ by positivity⟩⟩

/-- `x' = A(t) x` admits an exponential contraction on `[0, ∞)`. -/
def HasExpContraction (A : ℝ → X →L[ℝ] X) : Prop :=
  ∃ D lam : ℝ, HasExpContractionWith A D lam

/-- Exponential expansion (`P(t) = 0`) with constants `D, lam > 0` on `[0, ∞)`. -/
def HasExpExpansionWith (A : ℝ → X →L[ℝ] X) (D lam : ℝ) : Prop :=
  HasLinearExpDichotomyWith A (fun _ ↦ 0) D lam

lemma hasExpExpansionWith_def (A : ℝ → X →L[ℝ] X) (D lam : ℝ) :
    HasExpExpansionWith A D lam =
      HasLinearExpDichotomyWith A (fun _ ↦ 0) D lam := rfl

@[simp, grind =]
lemma hasExpExpansionWith_iff {A : ℝ → X →L[ℝ] X} {D lam : ℝ} :
    HasExpExpansionWith A D lam ↔
      0 < D ∧ 0 < lam ∧ ∀ t ≥ 0, ∀ s ≥ 0, t ≤ s →
        ‖evolFamily A t s‖ ≤ D * Real.exp (-lam * (s - t)) := by
  simp only [HasExpExpansionWith, hasLinearExpDichotomyWith_iff, ContinuousLinearMap.zero_comp,
    ContinuousLinearMap.comp_zero, norm_zero, sub_zero, ContinuousLinearMap.comp_id]
  refine ⟨fun ⟨hD, hlam, _, _, _, hbwd⟩ ↦ ⟨hD, hlam, hbwd⟩, fun ⟨hD, hlam, hbwd⟩ ↦
    ⟨hD, hlam, fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ _ ↦ by positivity, hbwd⟩⟩

/-- `x' = A(t) x` admits an exponential expansion on `[0, ∞)`. -/
def HasExpExpansion (A : ℝ → X →L[ℝ] X) : Prop :=
  ∃ D lam : ℝ, HasExpExpansionWith A D lam

lemma HasExpContractionWith.hasLinearExpDichotomy {A : ℝ → X →L[ℝ] X} {D lam : ℝ}
    (h : HasExpContractionWith A D lam) : HasLinearExpDichotomy A :=
  ⟨fun _ ↦ ContinuousLinearMap.id ℝ X, D, lam, h⟩

lemma HasExpExpansionWith.hasLinearExpDichotomy {A : ℝ → X →L[ℝ] X} {D lam : ℝ}
    (h : HasExpExpansionWith A D lam) : HasLinearExpDichotomy A :=
  ⟨fun _ ↦ 0, D, lam, h⟩

end ExponentialDichotomyBasic

section ExponentialDichotomyComplete

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- Bridge from `HasLinearExpDichotomyWith` (with `1 ≤ D`) to `Dynamics.HasContMuDichotomyOnWith`
on `[0, ∞)` with growth rate `Real.exp`. -/
theorem HasLinearExpDichotomyWith.hasContMuDichotomyOnWith {A : ℝ → X →L[ℝ] X}
    (hA : ContinuousOn A (Ici 0)) {P : ℝ → X →L[ℝ] X} {D lam : ℝ}
    (h : HasLinearExpDichotomyWith A P D lam) (hD1 : 1 ≤ D) :
    Dynamics.HasContMuDichotomyOnWith (Ici 0) (evolFamily A) P Real.exp lam 0 D := by
  rcases h with ⟨_, hlam, hidem, hcomm, hfwd, hbwd⟩
  have hker : ∀ t ≥ 0, ∀ s ≥ 0,
      Dynamics.RestrictsToKerEquiv (evolFamily A t s) (P s) (P t) := by
    intro t ht s hs
    have hmap : ∀ v : LinearMap.ker (P s : X →ₗ[ℝ] X),
        evolFamily A t s v ∈ LinearMap.ker (P t : X →ₗ[ℝ] X) := fun v ↦ by
      change P t (evolFamily A t s v) = 0
      have hc := DFunLike.congr_fun (hcomm t ht s hs) v.1
      rw [← ContinuousLinearMap.comp_apply, ← hc, ContinuousLinearMap.comp_apply]
      have hv0 : P s v.1 = 0 := v.2
      rw [hv0, map_zero]
    have hmap_inv : ∀ w : LinearMap.ker (P t : X →ₗ[ℝ] X),
        evolFamily A s t w ∈ LinearMap.ker (P s : X →ₗ[ℝ] X) := fun w ↦ by
      change P s (evolFamily A s t w) = 0
      have hc := DFunLike.congr_fun (hcomm s hs t ht) w.1
      rw [← ContinuousLinearMap.comp_apply, ← hc, ContinuousLinearMap.comp_apply]
      have hw0 : P t w.1 = 0 := w.2
      rw [hw0, map_zero]
    refine ⟨ContinuousLinearEquiv.equivOfInverse
      (((evolFamily A t s).comp (LinearMap.ker (P s : X →ₗ[ℝ] X)).subtypeL).codRestrict
        (LinearMap.ker (P t : X →ₗ[ℝ] X)) hmap)
      (((evolFamily A s t).comp (LinearMap.ker (P t : X →ₗ[ℝ] X)).subtypeL).codRestrict
        (LinearMap.ker (P s : X →ₗ[ℝ] X)) hmap_inv)
      (fun v ↦ Subtype.ext (evolFamily_comp_symm_apply hA s t v.1))
      (fun w ↦ Subtype.ext (evolFamily_comp_symm_apply hA t s w.1)), fun _ ↦ rfl⟩
  refine ⟨hlam, le_rfl, hD1, fun t ht ↦ hidem t ht, fun t ht s hs _ ↦ hcomm t ht s hs,
    fun t ht s hs _ ↦ hker t ht s hs, fun t ht s hs hst ↦ ?_, fun t ht s hs hts ↦ ?_⟩
  · have hrhs : D * (Real.exp t / Real.exp s) ^ (-lam) * Real.exp s ^ (0 : ℝ) =
        D * Real.exp (-lam * (t - s)) := by
      rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (t - s)]
    rw [hrhs]
    exact hfwd t ht s hs hst
  · have hback : Dynamics.contEvolBack (evolFamily A) P t s =
        (evolFamily A t s).comp (ContinuousLinearMap.id ℝ X - P s) := by
      ext x; symm
      have hid_s : IsIdempotentElem (P s) := hidem s hs
      refine Dynamics.eq_contEvolBack_of_mem_ker hid_s (hker s hs t ht) ?_
        (evolFamily_comp_symm_apply hA s t _)
      change P t (evolFamily A t s ((ContinuousLinearMap.id ℝ X - P s) x)) = 0
      have hc := DFunLike.congr_fun (hcomm t ht s hs) ((ContinuousLinearMap.id ℝ X - P s) x)
      rw [← ContinuousLinearMap.comp_apply, ← hc, ContinuousLinearMap.comp_apply]
      have hPP : P s (P s x) = P s x := by
        simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hidem s hs) x
      simp [hPP]
    have hrhs : D * (Real.exp s / Real.exp t) ^ (-lam) * Real.exp s ^ (0 : ℝ) =
        D * Real.exp (-lam * (s - t)) := by
      rw [Real.rpow_zero, mul_one, ← Real.exp_sub, ← Real.exp_mul, mul_comm (s - t)]
    rw [hback, hrhs, ContinuousLinearMap.comp_assoc]
    have hid_sub : (ContinuousLinearMap.id ℝ X - P s).comp (ContinuousLinearMap.id ℝ X - P s) =
        ContinuousLinearMap.id ℝ X - P s := by
      ext x
      have hPP : P s (P s x) = P s x := by
        simpa only [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun (hidem s hs) x
      simp [hPP]
    rw [hid_sub]
    exact hbwd t ht s hs hts

end ExponentialDichotomyComplete

/-! ### 4. $(L^p, L^q)$ Hyers–Ulam stability and Young exponent helpers -/

section HyersUlamDefinitions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `L > 0` is an $(L^p, L^q)$ Hyers–Ulam stability (HUS) constant for `x' = A(t) x + f(t, x)`
on `[0, ∞)`. -/
def IsHUSConstant (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (p q : ℝ≥0∞) (L : ℝ) : Prop :=
  0 < L ∧ ∀ ε > 0, ∀ y : ℝ → X, IsC1OnHalfLine y →
    MemLp (fun t ↦ derivWithin y (Ici 0) t - A t (y t) - f t (y t)) q halfLineVol →
    eLpNorm (fun t ↦ derivWithin y (Ici 0) t - A t (y t) - f t (y t)) q halfLineVol ≤
      ENNReal.ofReal ε →
    ∃ x : ℝ → X, IsSemilinearSol A f x ∧ MemLp (x - y) p halfLineVol ∧
      eLpNorm (x - y) p halfLineVol ≤ ENNReal.ofReal (L * ε)

lemma isHUSConstant_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (p q : ℝ≥0∞) (L : ℝ) :
    IsHUSConstant A f p q L =
      (0 < L ∧ ∀ ε > 0, ∀ y : ℝ → X, IsC1OnHalfLine y →
        MemLp (fun t ↦ derivWithin y (Ici 0) t - A t (y t) - f t (y t)) q halfLineVol →
        eLpNorm (fun t ↦ derivWithin y (Ici 0) t - A t (y t) - f t (y t)) q halfLineVol ≤
          ENNReal.ofReal ε →
        ∃ x : ℝ → X, IsSemilinearSol A f x ∧ MemLp (x - y) p halfLineVol ∧
          eLpNorm (x - y) p halfLineVol ≤ ENNReal.ofReal (L * ε)) := rfl

/-- Stronger variant of `IsHUSConstant` requiring stability for all functions `y` that are
differentiable on `[0, ∞)`. -/
def IsHUSConstantDiff (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (p q : ℝ≥0∞) (L : ℝ) : Prop :=
  0 < L ∧ ∀ ε > 0, ∀ y : ℝ → X, DifferentiableOn ℝ y (Ici 0) →
    MemLp (fun t ↦ derivWithin y (Ici 0) t - A t (y t) - f t (y t)) q halfLineVol →
    eLpNorm (fun t ↦ derivWithin y (Ici 0) t - A t (y t) - f t (y t)) q halfLineVol ≤
      ENNReal.ofReal ε →
    ∃ x : ℝ → X, IsSemilinearSol A f x ∧ MemLp (x - y) p halfLineVol ∧
      eLpNorm (x - y) p halfLineVol ≤ ENNReal.ofReal (L * ε)

lemma IsHUSConstantDiff.toIsHUSConstant {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X}
    {p q : ℝ≥0∞} {L : ℝ} (h : IsHUSConstantDiff A f p q L) :
    IsHUSConstant A f p q L :=
  ⟨h.1, fun ε hε y hy hmem hnorm ↦ h.2 ε hε y hy.1 hmem hnorm⟩

/-- `x' = A(t) x + f(t, x)` admits $(L^p, L^q)$ Hyers–Ulam stability on `[0, ∞)`. -/
def HasLpqHyersUlamStability (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (p q : ℝ≥0∞) : Prop :=
  ∃ L : ℝ, IsHUSConstant A f p q L

lemma hasLpqHyersUlamStability_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (p q : ℝ≥0∞) :
    HasLpqHyersUlamStability A f p q = ∃ L : ℝ, IsHUSConstant A f p q L := rfl

@[simp, grind =]
lemma hasLpqHyersUlamStability_iff {A : ℝ → X →L[ℝ] X} {f : ℝ → X → X} {p q : ℝ≥0∞} :
    HasLpqHyersUlamStability A f p q ↔ ∃ L : ℝ, IsHUSConstant A f p q L := Iff.rfl

end HyersUlamDefinitions

section YoungExponent

/-- Young's convolution exponent $r \in [1, \infty]$ satisfying $p^{-1} + 1 = q^{-1} + r^{-1}$ for
$1 \le q \le p \le \infty$. -/
noncomputable def youngExp (p q : ℝ≥0∞) : ℝ≥0∞ := (1 + p⁻¹ - q⁻¹)⁻¹

lemma youngExp_def (p q : ℝ≥0∞) : youngExp p q = (1 + p⁻¹ - q⁻¹)⁻¹ := rfl

lemma one_le_youngExp {p q : ℝ≥0∞} (hqp : q ≤ p) : 1 ≤ youngExp p q := by
  rw [youngExp_def, ENNReal.one_le_inv]
  have h1 : p⁻¹ ≤ q⁻¹ := ENNReal.inv_le_inv.mpr hqp
  exact tsub_le_iff_right.mpr (by simpa only [add_comm] using add_le_add_right h1 1)

lemma youngExp_inv_add_inv {p q : ℝ≥0∞} (hq : 1 ≤ q) :
    (youngExp p q)⁻¹ + q⁻¹ = 1 + p⁻¹ := by
  rw [youngExp_def, inv_inv]
  have hq1 : q⁻¹ ≤ 1 + p⁻¹ := (ENNReal.inv_le_one.mpr hq).trans le_self_add
  exact tsub_add_cancel_of_le hq1

lemma youngExp_eq_top_iff {p q : ℝ≥0∞} (hq : 1 ≤ q) (hqp : q ≤ p) :
    youngExp p q = ∞ ↔ p = ∞ ∧ q = 1 := by
  rw [youngExp_def, ENNReal.inv_eq_top]
  have hq1 : q⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hq
  constructor
  · intro h
    have hle : 1 + p⁻¹ ≤ q⁻¹ := tsub_eq_zero_iff_le.mp h
    have hp0 : p⁻¹ = 0 := by
      rcases eq_or_ne p ∞ with rfl | _
      · simp
      · have hqle : 1 + p⁻¹ ≤ 1 := hle.trans hq1
        have hp_le : p⁻¹ ≤ 0 :=
          (ENNReal.add_le_add_iff_left (a := 1) ENNReal.one_ne_top).mp (by simpa using hqle)
        exact le_antisymm hp_le zero_le
    have hp_top : p = ∞ := ENNReal.inv_eq_zero.mp hp0
    have hq_inv : q⁻¹ = 1 := le_antisymm hq1 (by simpa [hp0] using hle)
    exact ⟨hp_top, ENNReal.inv_eq_one.mp hq_inv⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- The $L^r(\mathbb{R})$ norm of `t ↦ 1_{[0,∞)}(t) e^{-λ t}` for `λ > 0` and `r ∈ [1, ∞]`,
taking the value `1` when `r = ∞` (paper convention `0^0 = 1`). -/
noncomputable def expKernelNorm (lam : ℝ) (r : ℝ≥0∞) : ℝ :=
  if r = ∞ then 1 else (1 / (lam * r.toReal)) ^ (1 / r.toReal)

lemma expKernelNorm_def (lam : ℝ) (r : ℝ≥0∞) :
    expKernelNorm lam r = if r = ∞ then 1 else (1 / (lam * r.toReal)) ^ (1 / r.toReal) := rfl

@[simp]
lemma expKernelNorm_top (lam : ℝ) : expKernelNorm lam ∞ = 1 := by
  simp [expKernelNorm_def]

lemma expKernelNorm_one (lam : ℝ) : expKernelNorm lam 1 = 1 / lam := by
  simp [expKernelNorm_def]

lemma expKernelNorm_pos {lam : ℝ} (hlam : 0 < lam) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    0 < expKernelNorm lam r := by
  rw [expKernelNorm_def]
  split_ifs with htop
  · exact one_pos
  · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' htop
    exact Real.rpow_pos_of_pos (div_pos one_pos (mul_pos hlam hr_pos)) _

lemma expKernelNorm_nonneg {lam : ℝ} (hlam : 0 < lam) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    0 ≤ expKernelNorm lam r := (expKernelNorm_pos hlam hr).le

lemma eLpNorm_exp_Ici_eq {lam : ℝ} (hlam : 0 < lam) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (fun t : ℝ ↦ if 0 ≤ t then Real.exp (-lam * t) else 0) r volume =
      ENNReal.ofReal (expKernelNorm lam r) := by
  let b : ℝ → ℝ := fun t ↦ if 0 ≤ t then Real.exp (-lam * t) else 0
  have hb_meas : Measurable b :=
    Measurable.ite measurableSet_Ici
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      measurable_const
  rcases eq_or_ne r ∞ with rfl | hr_top
  · rw [expKernelNorm_top, ENNReal.ofReal_one, eLpNorm_exponent_top hb_meas.aestronglyMeasurable]
    refine le_antisymm ?_ ?_
    · refine ENNReal.ofReal_one ▸ eLpNormEssSup_le_of_ae_bound (f := b) (μ := volume) (C := (1 : ℝ))
        (Filter.Eventually.of_forall fun t : ℝ ↦ ?_)
      dsimp [b]
      split_ifs with ht
      · rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam.le) ht)
      · simp
    · by_contra hlt
      push Not at hlt
      have hfin : eLpNormEssSup b volume ≠ ∞ := (lt_trans hlt ENNReal.one_lt_top).ne
      set c : ℝ := ((eLpNormEssSup b volume).toReal + 1) / 2
      have hc_lt1 : c < 1 := by
        have h1 : (eLpNormEssSup b volume).toReal < 1 :=
          (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).2 (by simpa using hlt)
        dsimp [c]; linarith
      have hc_pos : 0 < c := by
        have h0 : 0 ≤ (eLpNormEssSup b volume).toReal := ENNReal.toReal_nonneg
        dsimp [c]; linarith
      have hlt_c : eLpNormEssSup b volume < ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_toReal hfin]
        exact (ENNReal.ofReal_lt_ofReal_iff hc_pos).2 (by dsimp [c] at hc_lt1 ⊢; linarith)
      set T0 : ℝ := -Real.log c / lam
      have hT0_pos : 0 < T0 := div_pos (neg_pos.mpr (Real.log_neg hc_pos hc_lt1)) hlam
      have hae : ∀ᵐ t ∂volume.restrict (Ioo 0 T0), ‖b t‖ₑ ≤ eLpNormEssSup b volume :=
        ae_restrict_of_ae ae_le_eLpNormEssSup
      have hne : (ae (volume.restrict (Ioo 0 T0))).NeBot := by
        rw [Filter.neBot_iff, ne_eq, ae_eq_bot, Measure.restrict_eq_zero, Real.volume_Ioo]
        exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hT0_pos)).ne'
      have hae_pair : ∀ᵐ t ∂volume.restrict (Ioo 0 T0),
          t ∈ Ioo 0 T0 ∧ ‖b t‖ₑ ≤ eLpNormEssSup b volume :=
        (ae_restrict_mem measurableSet_Ioo).and hae
      obtain ⟨t, ht_mem, ht_le⟩ := hae_pair.exists
      have hbt_gt : ENNReal.ofReal c < ‖b t‖ₑ := by
        have ht0 : 0 ≤ t := ht_mem.1.le
        have harg : Real.log c < -lam * t := by
          have h1 : lam * t < -Real.log c := (lt_div_iff₀' hlam).1 ht_mem.2
          linarith
        have hexp : c < Real.exp (-lam * t) := by
          calc c = Real.exp (Real.log c) := (Real.exp_log hc_pos).symm
            _ < Real.exp (-lam * t) := Real.exp_lt_exp.mpr harg
        have hbt_eq : b t = Real.exp (-lam * t) := by simp [b, ht0]
        rw [hbt_eq, Real.eNorm_eq_ofReal (Real.exp_pos _).le]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 hexp
      exact not_lt_of_ge ht_le (lt_trans hlt_c hbt_gt)
  · have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hp1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr
    have hp_pos : 0 < r.toReal := zero_lt_one.trans_le hp1
    rw [expKernelNorm_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hr_top),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 hr_top hb_meas.aestronglyMeasurable]
    have h_int : ∫⁻ t : ℝ, ‖b t‖ₑ ^ r.toReal ∂volume =
        ENNReal.ofReal (1 / (lam * r.toReal)) := by
      have h_eq : (fun t : ℝ ↦ ‖b t‖ₑ ^ r.toReal) =
          Set.indicator (Ici (0 : ℝ))
            (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-(lam * r.toReal) * t))) := by
        ext t
        by_cases ht : 0 ≤ t
        · have hmem : t ∈ Ici (0 : ℝ) := ht
          have hbt : b t = Real.exp (-lam * t) := by simp [b, ht]
          rw [Set.indicator_of_mem hmem, hbt, Real.eNorm_eq_ofReal (Real.exp_pos _).le,
            ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp_pos.le, ← Real.exp_mul]
          congr 2; ring
        · have hmem : t ∉ Ici (0 : ℝ) := ht
          have hbt : b t = 0 := by simp [b, ht]
          rw [Set.indicator_of_notMem hmem, hbt]
          simp [ENNReal.zero_rpow_of_pos hp_pos]
      rw [h_eq, lintegral_indicator measurableSet_Ici, setLIntegral_congr Ioi_ae_eq_Ici.symm]
      have h_assoc : ∀ t : ℝ, Real.exp (-(lam * r.toReal) * t) =
          Real.exp (-(lam * r.toReal * t)) := fun t ↦ by ring_nf
      simp only [h_assoc]
      have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * r.toReal * t))) (Ioi 0) := by
        simpa only [pow_zero, one_mul] using
          TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi 0 (mul_pos hlam hp_pos)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_exp
        (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      have heval := TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (mul_pos hlam hp_pos)
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one] at heval
      rw [heval, pow_one]
    rw [h_int, ← ENNReal.ofReal_rpow_of_pos (div_pos one_pos (mul_pos hlam hp_pos))]

lemma eLpNorm_exp_Iic_eq {lam : ℝ} (hlam : 0 < lam) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (fun t : ℝ ↦ if t ≤ 0 then Real.exp (lam * t) else 0) r volume =
      ENNReal.ofReal (expKernelNorm lam r) := by
  have hb_meas : Measurable (fun t : ℝ ↦ if 0 ≤ t then Real.exp (-lam * t) else 0) :=
    Measurable.ite measurableSet_Ici
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable
      measurable_const
  have hcomp : (fun t : ℝ ↦ if t ≤ 0 then Real.exp (lam * t) else 0) =
      (fun t : ℝ ↦ if 0 ≤ t then Real.exp (-lam * t) else 0) ∘ Neg.neg := by
    ext t; simp [mul_comm]
  rw [hcomp, eLpNorm_comp_measurePreserving hb_meas.aestronglyMeasurable
    (Measure.measurePreserving_neg volume), eLpNorm_exp_Ici_eq hlam hr]

end YoungExponent

/-! ### 5. Basic non-vacuity witnesses -/

section NonVacuity

/-- The scalar equation `x' = -x` on `ℝ` admits an exponential contraction with `D = 1, lam = 1`. -/
theorem hasExpContractionWith_neg_id :
    HasExpContractionWith (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) 1 1 := by
  rw [hasExpContractionWith_iff]
  refine ⟨zero_lt_one, zero_lt_one, fun t ht s hs hst ↦ ?_⟩
  have hA : ContinuousOn (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) (Ici 0) := continuousOn_const
  have heq : evolFamily (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) t s =
      Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    let u : ℝ → ℝ := fun τ ↦ Real.exp (-(τ - s)) * x
    have hu : IsLinearSol (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) u := fun τ _ ↦ by
      have h1 : HasDerivAt (fun τ ↦ -(τ - s)) (-1) τ := by
        simpa [Pi.neg_def] using ((hasDerivAt_id τ).sub_const s).neg
      have hd : HasDerivAt u (-u τ) τ :=
        (h1.exp.mul_const x).congr_deriv (by dsimp [u]; ring)
      exact hd.hasDerivWithinAt
    have h0 := hu.eq_evolFamily hA ht hs
    simpa [u] using h0.symm
  rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ContinuousLinearMap.norm_id,
    mul_one, neg_mul, one_mul, one_mul]

/-- The scalar equation `x' = x` on `ℝ` admits an exponential expansion with `D = 1, lam = 1`. -/
theorem hasExpExpansionWith_id :
    HasExpExpansionWith (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) 1 1 := by
  rw [hasExpExpansionWith_iff]
  refine ⟨zero_lt_one, zero_lt_one, fun t ht s hs hts ↦ ?_⟩
  have hA : ContinuousOn (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) (Ici 0) := continuousOn_const
  have heq : evolFamily (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) t s =
      Real.exp (t - s) • ContinuousLinearMap.id ℝ ℝ := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    let u : ℝ → ℝ := fun τ ↦ Real.exp (τ - s) * x
    have hu : IsLinearSol (fun _ : ℝ ↦ ContinuousLinearMap.id ℝ ℝ) u := fun τ _ ↦ by
      have hd : HasDerivAt u (u τ) τ := by
        have h1 : HasDerivAt (fun τ ↦ τ - s) 1 τ := by
          simpa using (hasDerivAt_id τ).sub_const s
        simpa [u] using (h1.exp.mul_const x).congr_deriv (by ring)
      exact hd.hasDerivWithinAt
    have h0 := hu.eq_evolFamily hA ht hs
    simpa [u] using h0.symm
  rw [heq, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), ContinuousLinearMap.norm_id,
    mul_one, one_mul, neg_mul, one_mul, neg_sub]

end NonVacuity

end Papers.arxiv_2409_14108
