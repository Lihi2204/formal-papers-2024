module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813, https://arxiv.org/abs/2402.08813. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.Defs
public import PaperLib.Probability.MarkovProcess.WeightedErgodicity
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Integral Probability Metrics and Weighted Distances Between MDP Models

Definitions, Minkowski-functional inequalities, canonical metric identifications (total variation,
Wasserstein-1, and weighted total variation), weighted distances between MDP models, and the
additive-noise Wasserstein identity.

## Main declarations

* `Papers.arxiv_2402_08813.ipmDist`, `Papers.arxiv_2402_08813.minkowskiRel`,
  `Papers.arxiv_2402_08813.eq_IPM_main_of_ne_top`,
  `Papers.arxiv_2402_08813.eq_IPM_main_of_const_vanish`: integral probability metric `d_F`,
  Minkowski functional `ρ_F`, and the fundamental bound `|∫ f dν₁ - ∫ f dν₂| ≤ ρ_F(f) d_F(ν₁, ν₂)`
  with explicit `ENNReal` `0 * ⊤` / `⊤ * 0` guards (generalized to arbitrary test sets `F` and
  measures `ν₁, ν₂`).
* `Papers.arxiv_2402_08813.spanSemi`, `Papers.arxiv_2402_08813.ipmSetTV`,
  `Papers.arxiv_2402_08813.minkowskiRel_ipmSetTV`,
  `Papers.arxiv_2402_08813.ipmDist_ipmSetTV_eq_etvDist`: total variation identification.
* `Papers.arxiv_2402_08813.lipSemi`, `Papers.arxiv_2402_08813.ipmSetWas`,
  `Papers.arxiv_2402_08813.minkowskiRel_ipmSetWas`,
  `Papers.arxiv_2402_08813.ipmDist_ipmSetWas_le_wassersteinEDist`: Wasserstein-1 identification.
* `Papers.arxiv_2402_08813.oscWeightSemi`, `Papers.arxiv_2402_08813.ipmSetWeightedTV`,
  `Papers.arxiv_2402_08813.minkowskiRel_ipmSetWeightedTV`,
  `Papers.arxiv_2402_08813.ipmDist_ipmSetWeightedTV_eq_weightedTVDist`: weighted total variation
  identification.
* `Papers.arxiv_2402_08813.modelCostDistPair`, `Papers.arxiv_2402_08813.modelKernelDistPair`,
  `Papers.arxiv_2402_08813.modelCostDistMax`, `Papers.arxiv_2402_08813.modelKernelDistMax`:
  pair-policy and maximal weighted distances between MDP models.
* `Papers.arxiv_2402_08813.addNoiseKernel`,
  `Papers.arxiv_2402_08813.wassersteinEDist_addNoiseKernel_dirac`: additive-noise transition
  kernel and its `W₁` distance to the deterministic pushforward.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813`, Sections 5.1–5.2
and 5.4):
* `Definition \ref{def:IPM}` and `eq:IPM_main` (`main.tex:1029-1048`): `ipmDist`, `minkowskiRel`,
  `eq_IPM_main_of_ne_top`, `eq_IPM_main_of_const_vanish`.
* `Total variation`, `Wasserstein`, `Weighted total variation` (`main.tex:1051-1057`):
  `ipmSetTV`, `minkowskiRel_ipmSetTV`, `ipmDist_ipmSetTV_eq_etvDist`, `ipmSetWas`,
  `minkowskiRel_ipmSetWas`, `ipmDist_ipmSetWas_le_wassersteinEDist`, `ipmSetWeightedTV`,
  `minkowskiRel_ipmSetWeightedTV`, `ipmDist_ipmSetWeightedTV_eq_weightedTVDist`.
* `Definition \ref{def:model_distance}` (`main.tex:1064-1091`): `modelCostDistPair`,
  `modelKernelDistPair`, `modelCostDistMax`, `modelKernelDistMax`.
* `Additive noise Wasserstein formula` (`main.tex:1244-1253`): `addNoiseKernel`,
  `wassersteinEDist_addNoiseKernel_dirac`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_08813

/-! ### 1. IPM Distance and Minkowski Functional -/

section IPMCore

variable {S : Type*} [MeasurableSpace S] {w : S → ℝ}

/-- Integral probability metric `d_F(ν₁, ν₂) = sup_{f ∈ F} |∫ f dν₁ - ∫ f dν₂|` in `ℝ≥0∞`. -/
def ipmDist (F : Set (measurableWeightedSubmodule S w)) (ν₁ ν₂ : Measure S) : ℝ≥0∞ :=
  ⨆ f ∈ F, ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂|

/-- Definitional expansion of `ipmDist`. -/
theorem ipmDist_def (F : Set (measurableWeightedSubmodule S w)) (ν₁ ν₂ : Measure S) :
    ipmDist F ν₁ ν₂ =
      ⨆ f ∈ F, ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂| :=
  (rfl)

/-- Symmetry of `ipmDist`. -/
theorem ipmDist_symm (F : Set (measurableWeightedSubmodule S w)) (ν₁ ν₂ : Measure S) :
    ipmDist F ν₁ ν₂ = ipmDist F ν₂ ν₁ := by
  simp only [ipmDist_def, abs_sub_comm]

/-- `ipmDist F ν ν = 0` for any measure `ν`. -/
@[simp]
theorem ipmDist_self (F : Set (measurableWeightedSubmodule S w)) (ν : Measure S) :
    ipmDist F ν ν = 0 := by
  simp [ipmDist_def]

/-- Lower bound on `ipmDist` from a single test function `f ∈ F`. -/
theorem le_ipmDist {F : Set (measurableWeightedSubmodule S w)} {ν₁ ν₂ : Measure S}
    {f : measurableWeightedSubmodule S w} (hf : f ∈ F) :
    ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂| ≤ ipmDist F ν₁ ν₂ := by
  rw [ipmDist_def]
  exact le_biSup
    (fun f : measurableWeightedSubmodule S w ↦
      ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂|) hf

/-- Upper-bound characterization of `ipmDist`. -/
theorem ipmDist_le_iff {F : Set (measurableWeightedSubmodule S w)} {ν₁ ν₂ : Measure S}
    {r : ℝ≥0∞} :
    ipmDist F ν₁ ν₂ ≤ r ↔
      ∀ f ∈ F, ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂| ≤ r := by
  simp only [ipmDist_def, iSup_le_iff]

/-- Relative Minkowski functional `ρ_F(f) = inf { ρ > 0 : f / ρ ∈ F }` in `ℝ≥0∞`. -/
def minkowskiRel (F : Set (measurableWeightedSubmodule S w))
    (f : measurableWeightedSubmodule S w) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ≥0) (_ : 0 < ρ) (_ : (ρ⁻¹ : ℝ) • f ∈ F), (ρ : ℝ≥0∞)

/-- Definitional expansion of `minkowskiRel`. -/
theorem minkowskiRel_def (F : Set (measurableWeightedSubmodule S w))
    (f : measurableWeightedSubmodule S w) :
    minkowskiRel F f = ⨅ (ρ : ℝ≥0) (_ : 0 < ρ) (_ : (ρ⁻¹ : ℝ) • f ∈ F), (ρ : ℝ≥0∞) :=
  (rfl)

private lemma coe_smul_apply (c : ℝ) (f : measurableWeightedSubmodule S w) (s : S) :
    ((c • f : measurableWeightedSubmodule S w) : S → ℝ) s = c * (f : S → ℝ) s := by
  rw [Submodule.coe_smul_of_tower, WeightedSupFun.coe_smul]

private lemma coe_add_apply (f g : measurableWeightedSubmodule S w) (s : S) :
    ((f + g : measurableWeightedSubmodule S w) : S → ℝ) s = (f : S → ℝ) s + (g : S → ℝ) s := by
  rw [Submodule.coe_add, WeightedSupFun.coe_add]

private lemma coe_linear_comb_sub {a b : ℝ} (f g : measurableWeightedSubmodule S w) (s₁ s₂ : S) :
    ((a • f + b • g : measurableWeightedSubmodule S w) : S → ℝ) s₁ -
      ((a • f + b • g : measurableWeightedSubmodule S w) : S → ℝ) s₂ =
      a * ((f : S → ℝ) s₁ - (f : S → ℝ) s₂) + b * ((g : S → ℝ) s₁ - (g : S → ℝ) s₂) := by
  rw [coe_add_apply, coe_add_apply, coe_smul_apply, coe_smul_apply,
    coe_smul_apply, coe_smul_apply]
  ring

private lemma ofReal_abs_linear_comb_div_le {a b x y d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 < d) :
    ENNReal.ofReal (|a * x + b * y| / d) ≤
      ENNReal.ofReal a * ENNReal.ofReal (|x| / d) +
        ENNReal.ofReal b * ENNReal.ofReal (|y| / d) := by
  calc ENNReal.ofReal (|a * x + b * y| / d)
      ≤ ENNReal.ofReal (a * (|x| / d) + b * (|y| / d)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc |a * x + b * y| / d
            ≤ (a * |x| + b * |y|) / d := by
              refine div_le_div_of_nonneg_right ?_ hd.le
              calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
                _ = a * |x| + b * |y| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ = a * (|x| / d) + b * (|y| / d) := by ring
    _ = ENNReal.ofReal a * ENNReal.ofReal (|x| / d) +
          ENNReal.ofReal b * ENNReal.ofReal (|y| / d) := by
        rw [ENNReal.ofReal_add (mul_nonneg ha (div_nonneg (abs_nonneg _) hd.le))
          (mul_nonneg hb (div_nonneg (abs_nonneg _) hd.le)),
          ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

private lemma ofReal_abs_smul_inv {ρ : ℝ≥0} (hρ : 0 < ρ) (x : ℝ) :
    ENNReal.ofReal |(ρ⁻¹ : ℝ) * x| = (ρ : ℝ≥0∞)⁻¹ * ENNReal.ofReal |x| := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hρ)),
    ENNReal.ofReal_mul (by positivity), ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_inv hρ.ne']

private lemma ipm_scaling_bound {F : Set (measurableWeightedSubmodule S w)}
    {f : measurableWeightedSubmodule S w} {ν₁ ν₂ : Measure S}
    {ρ : ℝ≥0} (hρ : 0 < ρ) (hmem : (ρ⁻¹ : ℝ) • f ∈ F) :
    ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂| ≤
      (ρ : ℝ≥0∞) * ipmDist F ν₁ ν₂ := by
  have hmem_le := le_ipmDist (ν₁ := ν₁) (ν₂ := ν₂) hmem
  have hsmul : ∀ ν : Measure S,
      ∫ s, (((ρ⁻¹ : ℝ) • f : measurableWeightedSubmodule S w) : S → ℝ) s ∂ν =
        (ρ⁻¹ : ℝ) * ∫ s, (f : S → ℝ) s ∂ν := fun ν ↦ by
    simp_rw [coe_smul_apply]
    exact integral_const_mul _ _
  rw [hsmul ν₁, hsmul ν₂, ← mul_sub, ofReal_abs_smul_inv hρ] at hmem_le
  have hρ0 : (ρ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hρ.ne'
  calc ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂|
      = (ρ : ℝ≥0∞) * ((ρ : ℝ≥0∞)⁻¹ *
          ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂|) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hρ0 ENNReal.coe_ne_top, one_mul]
    _ ≤ (ρ : ℝ≥0∞) * ipmDist F ν₁ ν₂ := mul_le_mul_right hmem_le _

/-- Fundamental IPM inequality (`eq:IPM_main`): when neither `0 * ⊤` nor `⊤ * 0` occurs in
`ℝ≥0∞`, `|∫ f dν₁ - ∫ f dν₂| ≤ ρ_F(f) * d_F(ν₁, ν₂)`. -/
theorem eq_IPM_main_of_ne_top {F : Set (measurableWeightedSubmodule S w)}
    {f : measurableWeightedSubmodule S w} {ν₁ ν₂ : Measure S}
    (h_zero_top : ipmDist F ν₁ ν₂ ≠ ⊤ ∨ minkowskiRel F f ≠ 0)
    (h_top_zero : minkowskiRel F f ≠ ⊤ ∨ ipmDist F ν₁ ν₂ ≠ 0) :
    ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂| ≤
      minkowskiRel F f * ipmDist F ν₁ ν₂ := by
  by_cases htop : ipmDist F ν₁ ν₂ = ⊤
  · rcases h_zero_top with hne | hne0
    · exact absurd htop hne
    · rw [htop, ENNReal.mul_top hne0]
      exact le_top
  · by_cases hzero : ipmDist F ν₁ ν₂ = 0
    · rcases h_top_zero with hmink_ne_top | hne
      · rw [minkowskiRel_def] at hmink_ne_top
        have hex : ∃ (ρ : ℝ≥0), 0 < ρ ∧ (ρ⁻¹ : ℝ) • f ∈ F := by
          by_contra hno
          apply hmink_ne_top
          simp only [not_exists, not_and] at hno
          exact iInf_eq_top.mpr fun ρ ↦ iInf_eq_top.mpr fun hρ ↦
            iInf_eq_top.mpr fun hmem ↦ absurd hmem (hno ρ hρ)
        obtain ⟨ρ, hρ, hmem⟩ := hex
        exact (ipm_scaling_bound hρ hmem).trans (by simp [hzero])
      · exact absurd hzero hne
    · refine (ENNReal.div_le_iff_le_mul (Or.inl hzero) (Or.inl htop)).mp ?_
      rw [minkowskiRel_def]
      refine le_iInf fun ρ ↦ le_iInf fun hρ ↦ le_iInf fun hmem ↦ ?_
      exact (ENNReal.div_le_iff_le_mul (Or.inl hzero) (Or.inl htop)).mpr
        (ipm_scaling_bound hρ hmem)

/-- Fundamental IPM inequality (`eq:IPM_main`) when vanishing `ρ_F(f) = 0` (and the degenerate
`(⊤, 0)` pair) implies equal expectations under `ν₁` and `ν₂`. -/
theorem eq_IPM_main_of_const_vanish {F : Set (measurableWeightedSubmodule S w)}
    {f : measurableWeightedSubmodule S w} {ν₁ ν₂ : Measure S}
    (h_zero : minkowskiRel F f = 0 →
      ∫ s, (f : S → ℝ) s ∂ν₁ = ∫ s, (f : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F f = ⊤ → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (f : S → ℝ) s ∂ν₁ = ∫ s, (f : S → ℝ) s ∂ν₂) :
    ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂| ≤
      minkowskiRel F f * ipmDist F ν₁ ν₂ := by
  by_cases h0 : minkowskiRel F f = 0
  · simp [h_zero h0]
  · by_cases htop : minkowskiRel F f = ⊤
    · by_cases hd0 : ipmDist F ν₁ ν₂ = 0
      · simp [h_top htop hd0]
      · rw [htop, ENNReal.top_mul hd0]
        exact le_top
    · exact eq_IPM_main_of_ne_top (Or.inr h0) (Or.inl htop)

/-- Specialized IPM inequality when `minkowskiRel F f ≠ ⊤` and `minkowskiRel F f = 0` implies
equal expectations under `ν₁` and `ν₂`. -/
theorem eq_IPM_main_of_minkowski_ne_top {F : Set (measurableWeightedSubmodule S w)}
    {f : measurableWeightedSubmodule S w} {ν₁ ν₂ : Measure S}
    (h_ne_top : minkowskiRel F f ≠ ⊤)
    (h_zero : minkowskiRel F f = 0 →
      ∫ s, (f : S → ℝ) s ∂ν₁ = ∫ s, (f : S → ℝ) s ∂ν₂) :
    ENNReal.ofReal |∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂| ≤
      minkowskiRel F f * ipmDist F ν₁ ν₂ :=
  eq_IPM_main_of_const_vanish h_zero fun htop _ ↦ absurd htop h_ne_top

end IPMCore

/-! ### 2. Canonical IPM Identifications -/

section TotalVariationIPM

/-- Span seminorm `Span(f) = sup_{s₁, s₂} |f(s₁) - f(s₂)|` in `ℝ≥0∞`. -/
def spanSemi {S : Type*} (f : S → ℝ) : ℝ≥0∞ :=
  ⨆ (s₁ : S) (s₂ : S), ENNReal.ofReal |f s₁ - f s₂|

/-- Definitional expansion of `spanSemi`. -/
theorem spanSemi_def {S : Type*} (f : S → ℝ) :
    spanSemi f = ⨆ (s₁ : S) (s₂ : S), ENNReal.ofReal |f s₁ - f s₂| :=
  (rfl)

/-- `spanSemi` is finite for any function in `WeightedSupFun S (fun _ ↦ 1)`. -/
theorem spanSemi_ne_top {S : Type*} (f : WeightedSupFun S (fun _ ↦ 1)) :
    spanSemi (f : S → ℝ) ≠ ⊤ := by
  obtain ⟨C, _, hbdd⟩ := f.bdd
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * C)) ?_
  rw [spanSemi_def]
  refine iSup₂_le fun s₁ s₂ ↦ ENNReal.ofReal_le_ofReal ?_
  calc |f s₁ - f s₂| ≤ |f s₁| + |f s₂| := abs_sub _ _
    _ ≤ C * 1 + C * 1 := add_le_add (hbdd s₁) (hbdd s₂)
    _ = 2 * C := by ring

/-- Total-variation generator set `F_TV = { f ∈ B₁(S) : Span(f) ≤ 2 }`. -/
def ipmSetTV (S : Type*) [MeasurableSpace S] :
    Set (measurableWeightedSubmodule S (fun _ ↦ 1)) :=
  {f | spanSemi (f : S → ℝ) ≤ 2}

@[simp]
theorem mem_ipmSetTV_iff {S : Type*} [MeasurableSpace S]
    {f : measurableWeightedSubmodule S (fun _ ↦ 1)} :
    f ∈ ipmSetTV S ↔ spanSemi (f : S → ℝ) ≤ 2 :=
  Iff.rfl

/-- `ipmSetTV S` is convex. -/
theorem convex_ipmSetTV (S : Type*) [MeasurableSpace S] : Convex ℝ (ipmSetTV S) := by
  intro f hf g hg a b ha hb hab
  rw [mem_ipmSetTV_iff, spanSemi_def]
  refine iSup₂_le fun s₁ s₂ ↦ ?_
  have hf' : spanSemi (f : S → ℝ) ≤ 2 := mem_ipmSetTV_iff.mp hf
  have hg' : spanSemi (g : S → ℝ) ≤ 2 := mem_ipmSetTV_iff.mp hg
  rw [spanSemi_def] at hf' hg'
  have hf2 : ENNReal.ofReal |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| ≤ 2 :=
    (le_iSup₂ (f := fun s₁ s₂ ↦ ENNReal.ofReal |(f : S → ℝ) s₁ - (f : S → ℝ) s₂|) s₁ s₂).trans hf'
  have hg2 : ENNReal.ofReal |(g : S → ℝ) s₁ - (g : S → ℝ) s₂| ≤ 2 :=
    (le_iSup₂ (f := fun s₁ s₂ ↦ ENNReal.ofReal |(g : S → ℝ) s₁ - (g : S → ℝ) s₂|) s₁ s₂).trans hg'
  rw [coe_linear_comb_sub]
  have hstep := ofReal_abs_linear_comb_div_le (x := (f : S → ℝ) s₁ - (f : S → ℝ) s₂)
    (y := (g : S → ℝ) s₁ - (g : S → ℝ) s₂) ha hb zero_lt_one
  simp only [div_one] at hstep
  calc ENNReal.ofReal |a * ((f : S → ℝ) s₁ - (f : S → ℝ) s₂) +
        b * ((g : S → ℝ) s₁ - (g : S → ℝ) s₂)|
      ≤ ENNReal.ofReal a * 2 + ENNReal.ofReal b * 2 :=
        hstep.trans (add_le_add (mul_le_mul_right hf2 _) (mul_le_mul_right hg2 _))
    _ = (ENNReal.ofReal a + ENNReal.ofReal b) * 2 := (add_mul _ _ _).symm
    _ = 2 := by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one, one_mul]

/-- `ipmSetTV S` is balanced. -/
theorem balanced_ipmSetTV (S : Type*) [MeasurableSpace S] : Balanced ℝ (ipmSetTV S) := by
  rintro a ha _ ⟨f, hf, rfl⟩
  rw [mem_ipmSetTV_iff, spanSemi_def]
  refine iSup₂_le fun s₁ s₂ ↦ ?_
  have hrew : ((a • f : measurableWeightedSubmodule S _) : S → ℝ) s₁ -
      ((a • f : measurableWeightedSubmodule S _) : S → ℝ) s₂ =
      a * ((f : S → ℝ) s₁ - (f : S → ℝ) s₂) := by
    rw [coe_smul_apply, coe_smul_apply]
    ring
  rw [hrew, abs_mul]
  have hf' : spanSemi (f : S → ℝ) ≤ 2 := mem_ipmSetTV_iff.mp hf
  rw [spanSemi_def] at hf'
  have hle : |a| * |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| ≤ |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| :=
    mul_le_of_le_one_left (abs_nonneg _) (by simpa [Real.norm_eq_abs] using ha)
  exact (ENNReal.ofReal_le_ofReal hle).trans <|
    (le_iSup₂ (f := fun s₁ s₂ ↦ ENNReal.ofReal |(f : S → ℝ) s₁ - (f : S → ℝ) s₂|) s₁ s₂).trans hf'

/-- Minkowski functional of `ipmSetTV S` equals `1 / 2 * spanSemi f`. -/
theorem minkowskiRel_ipmSetTV {S : Type*} [MeasurableSpace S]
    (f : measurableWeightedSubmodule S (fun _ ↦ 1)) :
    minkowskiRel (ipmSetTV S) f = (1 / 2 : ℝ≥0∞) * spanSemi (f : S → ℝ) := by
  have hspan_smul : ∀ {ρ : ℝ≥0}, 0 < ρ →
      ((ρ⁻¹ : ℝ) • f ∈ ipmSetTV S ↔ (1 / 2 : ℝ≥0∞) * spanSemi (f : S → ℝ) ≤ (ρ : ℝ≥0∞)) := by
    intro ρ hρ
    rw [mem_ipmSetTV_iff, spanSemi_def, spanSemi_def]
    have hmul : (⨆ (s₁ : S) (s₂ : S), ENNReal.ofReal
        |(((ρ⁻¹ : ℝ) • f : measurableWeightedSubmodule S _) : S → ℝ) s₁ -
          (((ρ⁻¹ : ℝ) • f : measurableWeightedSubmodule S _) : S → ℝ) s₂|) =
        (ρ : ℝ≥0∞)⁻¹ *
          ⨆ (s₁ : S) (s₂ : S), ENNReal.ofReal |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| := by
      have hterm : ∀ s₁ s₂ : S, ENNReal.ofReal
          |(((ρ⁻¹ : ℝ) • f : measurableWeightedSubmodule S _) : S → ℝ) s₁ -
            (((ρ⁻¹ : ℝ) • f : measurableWeightedSubmodule S _) : S → ℝ) s₂| =
          (ρ : ℝ≥0∞)⁻¹ * ENNReal.ofReal |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| := fun s₁ s₂ ↦ by
        rw [coe_smul_apply, coe_smul_apply, ← mul_sub, ofReal_abs_smul_inv hρ]
      simp_rw [hterm, ENNReal.mul_iSup]
    rw [hmul]
    have hρ0 : (ρ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hρ.ne'
    have h2 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
    have h2t : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
    rw [one_div, mul_comm (2 : ℝ≥0∞)⁻¹, ENNReal.inv_mul_le_iff hρ0 ENNReal.coe_ne_top,
      ENNReal.mul_inv_le_iff h2 h2t, mul_comm (ρ : ℝ≥0∞) 2]
  refine le_antisymm ?_ ?_
  · by_cases h0 : (1 / 2 : ℝ≥0∞) * spanSemi (f : S → ℝ) = 0
    · rw [h0, le_zero_iff]
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
      rw [zero_add]
      have hmem := (hspan_smul hε).mpr (by rw [h0]; exact zero_le)
      exact (iInf_le _ ε).trans <| (iInf_le _ hε).trans (iInf_le _ hmem)
    · set r : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) * spanSemi (f : S → ℝ)
      have hr_ne_top : r ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top two_ne_zero)
          (spanSemi_ne_top (f : WeightedSupFun S (fun _ ↦ 1)))
      have hr_pos : 0 < r.toNNReal := ENNReal.toNNReal_pos h0 hr_ne_top
      have hmem := (hspan_smul hr_pos).mpr (by rw [ENNReal.coe_toNNReal hr_ne_top])
      calc minkowskiRel (ipmSetTV S) f
          ≤ (r.toNNReal : ℝ≥0∞) := (iInf_le _ r.toNNReal).trans <|
            (iInf_le _ hr_pos).trans (iInf_le _ hmem)
        _ = r := ENNReal.coe_toNNReal hr_ne_top
  · rw [minkowskiRel_def]
    refine le_iInf fun ρ ↦ le_iInf fun hρ ↦ le_iInf fun hmem ↦ ?_
    exact (hspan_smul hρ).mp hmem

/-- `minkowskiRel (ipmSetTV S) f` is always finite. -/
theorem minkowskiRel_ipmSetTV_ne_top {S : Type*} [MeasurableSpace S]
    (f : measurableWeightedSubmodule S (fun _ ↦ 1)) :
    minkowskiRel (ipmSetTV S) f ≠ ⊤ := by
  rw [minkowskiRel_ipmSetTV]
  exact ENNReal.mul_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top two_ne_zero)
    (spanSemi_ne_top (f : WeightedSupFun S (fun _ ↦ 1)))

/-- `spanSemi f = 0` iff `f` is constant. -/
theorem spanSemi_eq_zero_iff_const {S : Type*} (f : S → ℝ) :
    spanSemi f = 0 ↔ ∃ c : ℝ, ∀ s : S, f s = c := by
  constructor
  · intro h0
    by_cases hne : Nonempty S
    · obtain ⟨s₀⟩ := hne
      refine ⟨f s₀, fun s ↦ ?_⟩
      have hle : ENNReal.ofReal |f s - f s₀| ≤ 0 := by
        rw [← h0, spanSemi_def]
        exact le_iSup₂ (f := fun s₁ s₂ ↦ ENNReal.ofReal |f s₁ - f s₂|) s s₀
      have habs : |f s - f s₀| ≤ 0 := ENNReal.ofReal_eq_zero.mp (le_antisymm hle zero_le)
      exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)
    · refine ⟨0, fun s ↦ False.elim (hne ⟨s⟩)⟩
  · rintro ⟨c, hc⟩
    rw [spanSemi_def]
    simp [hc]

/-- Total-variation IPM equals `MeasureTheory.etvDist` on probability measures. -/
theorem ipmDist_ipmSetTV_eq_etvDist {S : Type*} [MeasurableSpace S] (ν₁ ν₂ : Measure S)
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ipmDist (ipmSetTV S) ν₁ ν₂ = etvDist ν₁ ν₂ := by
  have hle : ipmDist (ipmSetTV S) ν₁ ν₂ ≤ etvDist ν₁ ν₂ := by
    rw [ipmDist_le_iff]
    intro f hf
    have hne : Nonempty S := by
      by_contra h
      have h0 : (univ : Set S) = ∅ := univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
      have h1 : ν₁ univ = 1 := measure_univ
      rw [h0, measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨s₀⟩ := hne
    obtain ⟨C, _, hbdd⟩ := (f : WeightedSupFun S (fun _ ↦ 1)).bdd
    have hba : BddAbove (Set.range fun s ↦ (f : S → ℝ) s) :=
      ⟨C, by rintro y ⟨s, rfl⟩; simpa using (abs_le.mp (hbdd s)).2⟩
    have hbb : BddBelow (Set.range fun s ↦ (f : S → ℝ) s) :=
      ⟨-C, by rintro y ⟨s, rfl⟩; simpa using (abs_le.mp (hbdd s)).1⟩
    set a : ℝ := sInf (Set.range fun s ↦ (f : S → ℝ) s)
    set b : ℝ := sSup (Set.range fun s ↦ (f : S → ℝ) s)
    set m : ℝ := (a + b) / 2
    have hab : b - a ≤ 2 := by
      have : Nonempty S := ⟨s₀⟩
      rw [sub_le_iff_le_add]
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨s₁, rfl⟩
      rw [add_comm (2 : ℝ) a, ← sub_le_iff_le_add]
      refine le_csInf (Set.range_nonempty fun s ↦ (f : S → ℝ) s) ?_
      rintro _ ⟨s₂, rfl⟩
      have hf' : spanSemi (f : S → ℝ) ≤ 2 := mem_ipmSetTV_iff.mp hf
      rw [spanSemi_def] at hf'
      have hspan : ENNReal.ofReal |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| ≤ 2 :=
        (le_iSup₂ (f := fun s₁ s₂ ↦ ENNReal.ofReal |(f : S → ℝ) s₁ - (f : S → ℝ) s₂|)
          s₁ s₂).trans hf'
      have hr : |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| ≤ 2 :=
        (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp (hspan.trans_eq (by norm_num))
      linarith [(abs_le.mp hr).2]
    have hg_bdd : ∀ s : S, |(f : S → ℝ) s - m| ≤ 1 := fun s ↦ by
      have hsa : a ≤ (f : S → ℝ) s := csInf_le hbb ⟨s, rfl⟩
      have hsb : (f : S → ℝ) s ≤ b := le_csSup hba ⟨s, rfl⟩
      rw [abs_le]
      constructor <;> dsimp [m] <;> linarith
    have hm_f : Measurable fun s ↦ (f : S → ℝ) s := mem_measurableWeightedSubmodule_iff.mp f.2
    have hint₁ : Integrable (fun s ↦ (f : S → ℝ) s) ν₁ :=
      integrable_of_mem_probWeightedSet ((probWeightedSet_const_one ν₁).mpr inferInstance) hm_f
    have hint₂ : Integrable (fun s ↦ (f : S → ℝ) s) ν₂ :=
      integrable_of_mem_probWeightedSet ((probWeightedSet_const_one ν₂).mpr inferInstance) hm_f
    have hdiff : ∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂ =
        ∫ s, ((f : S → ℝ) s - m) ∂ν₁ - ∫ s, ((f : S → ℝ) s - m) ∂ν₂ := by
      rw [integral_sub hint₁ (integrable_const m), integral_sub hint₂ (integrable_const m),
        integral_const, integral_const, smul_eq_mul, smul_eq_mul, probReal_univ, probReal_univ]
      ring
    have htv := abs_integral_sub_le_weightedTVDist (W := fun _ ↦ (1 : ℝ)) (μ := ν₁) (ν := ν₂)
      (integrable_const 1) (integrable_const 1) (hm_f.sub measurable_const) hg_bdd
    rw [weightedTVDist_one] at htv
    rw [hdiff]
    calc ENNReal.ofReal |∫ s, ((f : S → ℝ) s - m) ∂ν₁ - ∫ s, ((f : S → ℝ) s - m) ∂ν₂|
        ≤ ENNReal.ofReal (tvDist ν₁ ν₂) := ENNReal.ofReal_le_ofReal htv
      _ = etvDist ν₁ ν₂ := by
        rw [tvDist, ENNReal.ofReal_toReal (etvDist_ne_top ν₁ ν₂)]
  refine le_antisymm hle ?_
  have hne_top : ipmDist (ipmSetTV S) ν₁ ν₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (etvDist_ne_top ν₁ ν₂) hle
  have htv_le : tvDist ν₁ ν₂ ≤ (ipmDist (ipmSetTV S) ν₁ ν₂).toReal := by
    rw [← weightedTVDist_one]
    refine (weightedTVDist_le_iff (integrable_const 1) (integrable_const 1)
      ENNReal.toReal_nonneg).mpr fun h hm hbdd ↦ ?_
    let h' : WeightedSupFun S (fun _ ↦ 1) :=
      weightedSupFunOf h zero_le_one (fun s ↦ by simpa using hbdd s)
    have heq : (h' : S → ℝ) = h := funext fun s ↦ weightedSupFunOf_apply _ _ _ s
    have hm' : Measurable (h' : S → ℝ) := heq ▸ hm
    let h'' : measurableWeightedSubmodule S (fun _ ↦ 1) :=
      ⟨h', mem_measurableWeightedSubmodule_iff.mpr hm'⟩
    have hmem : h'' ∈ ipmSetTV S := by
      rw [mem_ipmSetTV_iff, spanSemi_def]
      refine iSup₂_le fun s₁ s₂ ↦ ?_
      have heq_s : ∀ s, (h'' : S → ℝ) s = h s := fun s ↦ congrFun heq s
      rw [heq_s s₁, heq_s s₂]
      calc ENNReal.ofReal |h s₁ - h s₂| ≤ ENNReal.ofReal 2 := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc |h s₁ - h s₂| ≤ |h s₁| + |h s₂| := abs_sub _ _
              _ ≤ 1 + 1 := add_le_add (hbdd s₁) (hbdd s₂)
              _ = 2 := by norm_num
        _ = 2 := by norm_num
    have hipm := le_ipmDist (ν₁ := ν₁) (ν₂ := ν₂) hmem
    have heq'' : (fun s ↦ (h'' : S → ℝ) s) = h := heq
    rw [heq''] at hipm
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hipm
  calc etvDist ν₁ ν₂ = ENNReal.ofReal (tvDist ν₁ ν₂) := by
        rw [tvDist, ENNReal.ofReal_toReal (etvDist_ne_top ν₁ ν₂)]
    _ ≤ ENNReal.ofReal (ipmDist (ipmSetTV S) ν₁ ν₂).toReal := ENNReal.ofReal_le_ofReal htv_le
    _ = ipmDist (ipmSetTV S) ν₁ ν₂ := ENNReal.ofReal_toReal hne_top

end TotalVariationIPM

section WassersteinIPM

/-- Lipschitz seminorm `Lip(f) = inf { K ≥ 0 : LipschitzWith K f }` in `ℝ≥0∞`. -/
def lipSemi {S : Type*} [PseudoMetricSpace S] (f : S → ℝ) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞)

/-- Definitional expansion of `lipSemi`. -/
theorem lipSemi_def {S : Type*} [PseudoMetricSpace S] (f : S → ℝ) :
    lipSemi f = ⨅ (K : ℝ≥0) (_ : LipschitzWith K f), (K : ℝ≥0∞) :=
  (rfl)

/-- Wasserstein-1 generator set `F_{Was,w} = { f ∈ B_w(S) : LipschitzWith 1 f }`. -/
def ipmSetWas (S : Type*) [MetricSpace S] [MeasurableSpace S] (w : S → ℝ) :
    Set (measurableWeightedSubmodule S w) :=
  {f | LipschitzWith 1 (f : S → ℝ)}

@[simp]
theorem mem_ipmSetWas_iff {S : Type*} [MetricSpace S] [MeasurableSpace S] {w : S → ℝ}
    {f : measurableWeightedSubmodule S w} :
    f ∈ ipmSetWas S w ↔ LipschitzWith 1 (f : S → ℝ) :=
  Iff.rfl

/-- `ipmSetWas S w` is convex. -/
theorem convex_ipmSetWas (S : Type*) [MetricSpace S] [MeasurableSpace S] (w : S → ℝ) :
    Convex ℝ (ipmSetWas S w) := by
  intro f hf g hg a b ha hb hab
  rw [mem_ipmSetWas_iff, lipschitzWith_iff_dist_le_mul]
  intro s₁ s₂
  have hf' := (lipschitzWith_iff_dist_le_mul.mp (mem_ipmSetWas_iff.mp hf)) s₁ s₂
  have hg' := (lipschitzWith_iff_dist_le_mul.mp (mem_ipmSetWas_iff.mp hg)) s₁ s₂
  rw [Real.dist_eq] at hf' hg' ⊢
  rw [coe_linear_comb_sub]
  calc |a * ((f : S → ℝ) s₁ - (f : S → ℝ) s₂) + b * ((g : S → ℝ) s₁ - (g : S → ℝ) s₂)|
      ≤ |a * ((f : S → ℝ) s₁ - (f : S → ℝ) s₂)| +
          |b * ((g : S → ℝ) s₁ - (g : S → ℝ) s₂)| := abs_add_le _ _
    _ = a * |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| +
          b * |(g : S → ℝ) s₁ - (g : S → ℝ) s₂| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (1 * dist s₁ s₂) + b * (1 * dist s₁ s₂) := by
        simp only [NNReal.coe_one] at hf' hg'
        exact add_le_add (mul_le_mul_of_nonneg_left hf' ha) (mul_le_mul_of_nonneg_left hg' hb)
    _ = (1 : ℝ≥0) * dist s₁ s₂ := by
        have hadd : a * (1 * dist s₁ s₂) + b * (1 * dist s₁ s₂) = (a + b) * dist s₁ s₂ := by ring
        rw [hadd, hab, one_mul, NNReal.coe_one, one_mul]

/-- `ipmSetWas S w` is balanced. -/
theorem balanced_ipmSetWas (S : Type*) [MetricSpace S] [MeasurableSpace S] (w : S → ℝ) :
    Balanced ℝ (ipmSetWas S w) := by
  rintro a ha _ ⟨f, hf, rfl⟩
  rw [mem_ipmSetWas_iff, lipschitzWith_iff_dist_le_mul]
  intro s₁ s₂
  have hf' := (lipschitzWith_iff_dist_le_mul.mp (mem_ipmSetWas_iff.mp hf)) s₁ s₂
  rw [Real.dist_eq] at hf' ⊢
  rw [coe_smul_apply, coe_smul_apply, ← mul_sub, abs_mul]
  calc |a| * |(f : S → ℝ) s₁ - (f : S → ℝ) s₂|
      ≤ 1 * |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| :=
        mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using ha) (abs_nonneg _)
    _ = |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| := one_mul _
    _ ≤ (1 : ℝ≥0) * dist s₁ s₂ := hf'

/-- Minkowski functional of `ipmSetWas S w` equals `lipSemi f`. -/
theorem minkowskiRel_ipmSetWas {S : Type*} [MetricSpace S] [MeasurableSpace S] {w : S → ℝ}
    (f : measurableWeightedSubmodule S w) :
    minkowskiRel (ipmSetWas S w) f = lipSemi (f : S → ℝ) := by
  have hmem_iff : ∀ {ρ : ℝ≥0}, 0 < ρ →
      ((ρ⁻¹ : ℝ) • f ∈ ipmSetWas S w ↔ LipschitzWith ρ (f : S → ℝ)) := by
    intro ρ hρ
    rw [mem_ipmSetWas_iff, lipschitzWith_iff_dist_le_mul, lipschitzWith_iff_dist_le_mul]
    have hρpos : (0 : ℝ) < ρ := NNReal.coe_pos.mpr hρ
    constructor <;> intro h s₁ s₂
    · have hs := h s₁ s₂
      rw [Real.dist_eq] at hs ⊢
      rw [coe_smul_apply, coe_smul_apply, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hρpos), NNReal.coe_one, one_mul] at hs
      exact (inv_mul_le_iff₀ hρpos).mp hs
    · have hs := h s₁ s₂
      rw [Real.dist_eq] at hs ⊢
      rw [coe_smul_apply, coe_smul_apply, ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.mpr hρpos), NNReal.coe_one, one_mul]
      exact (inv_mul_le_iff₀ hρpos).mpr hs
  refine le_antisymm ?_ ?_
  · rw [lipSemi_def]
    refine le_iInf fun K ↦ le_iInf fun hK ↦ ?_
    rcases eq_or_ne K 0 with rfl | hK0
    · rw [ENNReal.coe_zero, nonpos_iff_eq_zero]
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
      rw [zero_add]
      have hmem := (hmem_iff hε).mpr (hK.weaken zero_le)
      exact (iInf_le _ ε).trans <| (iInf_le _ hε).trans (iInf_le _ hmem)
    · have hKpos : 0 < K := pos_iff_ne_zero.mpr hK0
      have hmem := (hmem_iff hKpos).mpr hK
      exact (iInf_le _ K).trans <| (iInf_le _ hKpos).trans (iInf_le _ hmem)
  · rw [minkowskiRel_def]
    refine le_iInf fun ρ ↦ le_iInf fun hρ ↦ le_iInf fun hmem ↦ ?_
    have hK := (hmem_iff hρ).mp hmem
    rw [lipSemi_def]
    exact (iInf_le _ ρ).trans (iInf_le _ hK)

/-- `lipSemi f = 0` iff `f` is constant. -/
theorem lipSemi_eq_zero_iff_const {S : Type*} [MetricSpace S] (f : S → ℝ) :
    lipSemi f = 0 ↔ ∃ c : ℝ, ∀ s : S, f s = c := by
  constructor
  · intro h0
    by_cases hne : Nonempty S
    · obtain ⟨s₀⟩ := hne
      refine ⟨f s₀, fun s ↦ ?_⟩
      have hdist : dist (f s) (f s₀) = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) dist_nonneg
        rw [zero_add]
        have hden : 0 < dist s s₀ + 1 := by linarith [dist_nonneg (x := s) (y := s₀)]
        let δ : ℝ≥0 := ⟨ε / (dist s s₀ + 1), div_nonneg hε.le hden.le⟩
        have hδ : (0 : ℝ≥0∞) < δ := ENNReal.coe_pos.mpr (div_pos hε hden)
        have hlt : lipSemi f < δ := by rw [h0]; exact hδ
        rw [lipSemi_def, iInf_lt_iff] at hlt
        obtain ⟨K, hKlt⟩ := hlt
        rw [iInf_lt_iff] at hKlt
        obtain ⟨hK, hKδ⟩ := hKlt
        have hK_le : (K : ℝ) ≤ δ := (ENNReal.coe_lt_coe.mp hKδ).le
        have hδ_coe : (δ : ℝ) = ε / (dist s s₀ + 1) := (rfl)
        calc dist (f s) (f s₀) ≤ (K : ℝ) * dist s s₀ := hK.dist_le_mul s s₀
          _ ≤ (δ : ℝ) * dist s s₀ := mul_le_mul_of_nonneg_right hK_le dist_nonneg
          _ = ε * (dist s s₀ / (dist s s₀ + 1)) := by rw [hδ_coe]; ring
          _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith)) hε.le
          _ = ε := mul_one _
      exact dist_eq_zero.mp hdist
    · refine ⟨0, fun s ↦ False.elim (hne ⟨s⟩)⟩
  · rintro ⟨c, hc⟩
    rw [lipSemi_def, ← le_zero_iff]
    refine (iInf_le _ (0 : ℝ≥0)).trans <| iInf_le _ ?_
    rw [lipschitzWith_iff_dist_le_mul]
    intro s₁ s₂
    simp [hc s₁, hc s₂]

/-- Wasserstein-1 IPM is bounded above by `TauCeti.wassersteinEDist 1`. -/
theorem ipmDist_ipmSetWas_le_wassersteinEDist {S : Type*} [MetricSpace S] [MeasurableSpace S]
    {w : S → ℝ} {ν₁ ν₂ : Measure S} (hν₁ : ν₁ ∈ probWeightedSet S w)
    (hν₂ : ν₂ ∈ probWeightedSet S w) :
    ipmDist (ipmSetWas S w) ν₁ ν₂ ≤ wassersteinEDist 1 ν₁ ν₂ := by
  rw [ipmDist_le_iff]
  intro f hf
  have hlip : LipschitzWith 1 (f : S → ℝ) := mem_ipmSetWas_iff.mp hf
  have hm : Measurable fun s ↦ (f : S → ℝ) s := mem_measurableWeightedSubmodule_iff.mp f.2
  have h₁ : Integrable (fun s ↦ (f : S → ℝ) s) ν₁ := integrable_of_mem_probWeightedSet hν₁ hm
  have h₂ : Integrable (fun s ↦ (f : S → ℝ) s) ν₂ := integrable_of_mem_probWeightedSet hν₂ hm
  rcases le_total 0 (∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂) with h | h
  · rw [abs_of_nonneg h]
    exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip h₁ h₂
  · rw [abs_of_nonpos h, neg_sub]
    have hneg := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one
      hlip.neg h₁.neg h₂.neg
    simpa [integral_neg, sub_eq_add_neg, add_comm] using hneg

end WassersteinIPM

section WeightedTVIPM

/-- Weighted oscillation seminorm `Osc_w(f) = sup_{s₁, s₂} |f(s₁) - f(s₂)| / (w(s₁) + w(s₂))`
in `ℝ≥0∞`. -/
def oscWeightSemi {S : Type*} (w : S → ℝ) (f : S → ℝ) : ℝ≥0∞ :=
  ⨆ (s₁ : S) (s₂ : S), ENNReal.ofReal (|f s₁ - f s₂| / (w s₁ + w s₂))

/-- Definitional expansion of `oscWeightSemi`. -/
theorem oscWeightSemi_def {S : Type*} (w : S → ℝ) (f : S → ℝ) :
    oscWeightSemi w f = ⨆ (s₁ : S) (s₂ : S), ENNReal.ofReal (|f s₁ - f s₂| / (w s₁ + w s₂)) :=
  (rfl)

/-- `oscWeightSemi w f` is finite for `f : WeightedSupFun S w` whenever `1 ≤ w` pointwise. -/
theorem oscWeightSemi_ne_top {S : Type*} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (f : WeightedSupFun S w) : oscWeightSemi w (f : S → ℝ) ≠ ⊤ := by
  obtain ⟨C, _, hbdd⟩ := f.bdd
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C)) ?_
  rw [oscWeightSemi_def]
  refine iSup₂_le fun s₁ s₂ ↦ ENNReal.ofReal_le_ofReal ?_
  have hw_pos : 0 < w s₁ + w s₂ := by linarith [hw s₁, hw s₂]
  refine (div_le_iff₀ hw_pos).mpr ?_
  calc |f s₁ - f s₂| ≤ |f s₁| + |f s₂| := abs_sub _ _
    _ ≤ C * w s₁ + C * w s₂ := add_le_add (hbdd s₁) (hbdd s₂)
    _ = C * (w s₁ + w s₂) := by ring

/-- Weighted total-variation generator set `F_{TV,w} = { f ∈ B_w(S) : Osc_w(f) ≤ 1 }`. -/
def ipmSetWeightedTV (S : Type*) [MeasurableSpace S] (w : S → ℝ) :
    Set (measurableWeightedSubmodule S w) :=
  {f | oscWeightSemi w (f : S → ℝ) ≤ 1}

@[simp]
theorem mem_ipmSetWeightedTV_iff {S : Type*} [MeasurableSpace S] {w : S → ℝ}
    {f : measurableWeightedSubmodule S w} :
    f ∈ ipmSetWeightedTV S w ↔ oscWeightSemi w (f : S → ℝ) ≤ 1 :=
  Iff.rfl

/-- `ipmSetWeightedTV S w` is convex. -/
theorem convex_ipmSetWeightedTV (S : Type*) [MeasurableSpace S] (w : S → ℝ) :
    Convex ℝ (ipmSetWeightedTV S w) := by
  intro f hf g hg a b ha hb hab
  rw [mem_ipmSetWeightedTV_iff, oscWeightSemi_def]
  refine iSup₂_le fun s₁ s₂ ↦ ?_
  rw [coe_linear_comb_sub]
  rcases le_or_gt (w s₁ + w s₂) 0 with hw0 | hw_pos
  · rw [ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hw0)]
    exact zero_le
  · have hf' : oscWeightSemi w (f : S → ℝ) ≤ 1 := mem_ipmSetWeightedTV_iff.mp hf
    have hg' : oscWeightSemi w (g : S → ℝ) ≤ 1 := mem_ipmSetWeightedTV_iff.mp hg
    rw [oscWeightSemi_def] at hf' hg'
    have hf1 : ENNReal.ofReal (|(f : S → ℝ) s₁ - (f : S → ℝ) s₂| / (w s₁ + w s₂)) ≤ 1 :=
      (le_iSup₂ (f := fun s₁ s₂ ↦
        ENNReal.ofReal (|(f : S → ℝ) s₁ - (f : S → ℝ) s₂| / (w s₁ + w s₂))) s₁ s₂).trans hf'
    have hg1 : ENNReal.ofReal (|(g : S → ℝ) s₁ - (g : S → ℝ) s₂| / (w s₁ + w s₂)) ≤ 1 :=
      (le_iSup₂ (f := fun s₁ s₂ ↦
        ENNReal.ofReal (|(g : S → ℝ) s₁ - (g : S → ℝ) s₂| / (w s₁ + w s₂))) s₁ s₂).trans hg'
    have hstep := ofReal_abs_linear_comb_div_le (x := (f : S → ℝ) s₁ - (f : S → ℝ) s₂)
      (y := (g : S → ℝ) s₁ - (g : S → ℝ) s₂) ha hb hw_pos
    calc ENNReal.ofReal (|a * ((f : S → ℝ) s₁ - (f : S → ℝ) s₂) +
          b * ((g : S → ℝ) s₁ - (g : S → ℝ) s₂)| / (w s₁ + w s₂))
        ≤ ENNReal.ofReal a * 1 + ENNReal.ofReal b * 1 :=
          hstep.trans (add_le_add (mul_le_mul_right hf1 _) (mul_le_mul_right hg1 _))
      _ = 1 := by
        rw [mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

/-- `ipmSetWeightedTV S w` is balanced. -/
theorem balanced_ipmSetWeightedTV (S : Type*) [MeasurableSpace S] (w : S → ℝ) :
    Balanced ℝ (ipmSetWeightedTV S w) := by
  rintro a ha _ ⟨f, hf, rfl⟩
  rw [mem_ipmSetWeightedTV_iff, oscWeightSemi_def]
  refine iSup₂_le fun s₁ s₂ ↦ ?_
  rw [coe_smul_apply, coe_smul_apply, ← mul_sub, abs_mul]
  rcases le_or_gt (w s₁ + w s₂) 0 with hw0 | hw_pos
  · rw [ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonneg_of_nonpos (mul_nonneg (abs_nonneg _)
      (abs_nonneg _)) hw0)]
    exact zero_le
  · have hf' : oscWeightSemi w (f : S → ℝ) ≤ 1 := mem_ipmSetWeightedTV_iff.mp hf
    rw [oscWeightSemi_def] at hf'
    have hle : |a| * |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| / (w s₁ + w s₂) ≤
        |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| / (w s₁ + w s₂) := by
      refine div_le_div_of_nonneg_right ?_ hw_pos.le
      exact mul_le_of_le_one_left (abs_nonneg _) (by simpa [Real.norm_eq_abs] using ha)
    exact (ENNReal.ofReal_le_ofReal hle).trans <|
      (le_iSup₂ (f := fun s₁ s₂ ↦
        ENNReal.ofReal (|(f : S → ℝ) s₁ - (f : S → ℝ) s₂| / (w s₁ + w s₂))) s₁ s₂).trans hf'

/-- Minkowski functional of `ipmSetWeightedTV S w` equals `oscWeightSemi w f` when `1 ≤ w`. -/
theorem minkowskiRel_ipmSetWeightedTV {S : Type*} [MeasurableSpace S] {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (f : measurableWeightedSubmodule S w) :
    minkowskiRel (ipmSetWeightedTV S w) f = oscWeightSemi w (f : S → ℝ) := by
  have hosc_smul : ∀ {ρ : ℝ≥0}, 0 < ρ →
      ((ρ⁻¹ : ℝ) • f ∈ ipmSetWeightedTV S w ↔ oscWeightSemi w (f : S → ℝ) ≤ (ρ : ℝ≥0∞)) := by
    intro ρ hρ
    rw [mem_ipmSetWeightedTV_iff, oscWeightSemi_def, oscWeightSemi_def]
    have hmul : (⨆ (s₁ : S) (s₂ : S), ENNReal.ofReal
        (|(((ρ⁻¹ : ℝ) • f : measurableWeightedSubmodule S w) : S → ℝ) s₁ -
          (((ρ⁻¹ : ℝ) • f : measurableWeightedSubmodule S w) : S → ℝ) s₂| / (w s₁ + w s₂))) =
        (ρ : ℝ≥0∞)⁻¹ * ⨆ (s₁ : S) (s₂ : S),
          ENNReal.ofReal (|(f : S → ℝ) s₁ - (f : S → ℝ) s₂| / (w s₁ + w s₂)) := by
      have hterm : ∀ s₁ s₂ : S, ENNReal.ofReal
          (|(((ρ⁻¹ : ℝ) • f : measurableWeightedSubmodule S w) : S → ℝ) s₁ -
            (((ρ⁻¹ : ℝ) • f : measurableWeightedSubmodule S w) : S → ℝ) s₂| / (w s₁ + w s₂)) =
          (ρ : ℝ≥0∞)⁻¹ *
            ENNReal.ofReal (|(f : S → ℝ) s₁ - (f : S → ℝ) s₂| / (w s₁ + w s₂)) :=
        fun s₁ s₂ ↦ by
          rw [coe_smul_apply, coe_smul_apply, ← mul_sub, abs_mul,
            abs_of_pos (inv_pos.mpr (NNReal.coe_pos.mpr hρ)), mul_div_assoc,
            ENNReal.ofReal_mul (by positivity), ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal,
            ENNReal.coe_inv hρ.ne']
      simp_rw [hterm, ENNReal.mul_iSup]
    rw [hmul]
    have hρ0 : (ρ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hρ.ne'
    rw [ENNReal.inv_mul_le_iff hρ0 ENNReal.coe_ne_top, mul_one]
  refine le_antisymm ?_ ?_
  · by_cases h0 : oscWeightSemi w (f : S → ℝ) = 0
    · rw [h0, le_zero_iff]
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
      rw [zero_add]
      have hmem := (hosc_smul hε).mpr (by rw [h0]; exact zero_le)
      exact (iInf_le _ ε).trans <| (iInf_le _ hε).trans (iInf_le _ hmem)
    · have hne_top := oscWeightSemi_ne_top hw (f : WeightedSupFun S w)
      have hr_pos : 0 < (oscWeightSemi w (f : S → ℝ)).toNNReal :=
        ENNReal.toNNReal_pos h0 hne_top
      have hmem := (hosc_smul hr_pos).mpr (by rw [ENNReal.coe_toNNReal hne_top])
      calc minkowskiRel (ipmSetWeightedTV S w) f
          ≤ ((oscWeightSemi w (f : S → ℝ)).toNNReal : ℝ≥0∞) :=
            (iInf_le _ _).trans <| (iInf_le _ hr_pos).trans (iInf_le _ hmem)
        _ = oscWeightSemi w (f : S → ℝ) := ENNReal.coe_toNNReal hne_top
  · rw [minkowskiRel_def]
    refine le_iInf fun ρ ↦ le_iInf fun hρ ↦ le_iInf fun hmem ↦ ?_
    exact (hosc_smul hρ).mp hmem

/-- `minkowskiRel (ipmSetWeightedTV S w) f` is always finite when `1 ≤ w`. -/
theorem minkowskiRel_ipmSetWeightedTV_ne_top {S : Type*} [MeasurableSpace S] {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) (f : measurableWeightedSubmodule S w) :
    minkowskiRel (ipmSetWeightedTV S w) f ≠ ⊤ := by
  rw [minkowskiRel_ipmSetWeightedTV hw]
  exact oscWeightSemi_ne_top hw (f : WeightedSupFun S w)

/-- `oscWeightSemi w f = 0` iff `f` is constant whenever `1 ≤ w`. -/
theorem oscWeightSemi_eq_zero_iff_const {S : Type*} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (f : S → ℝ) : oscWeightSemi w f = 0 ↔ ∃ c : ℝ, ∀ s : S, f s = c := by
  constructor
  · intro h0
    by_cases hne : Nonempty S
    · obtain ⟨s₀⟩ := hne
      refine ⟨f s₀, fun s ↦ ?_⟩
      have hle : ENNReal.ofReal (|f s - f s₀| / (w s + w s₀)) ≤ 0 := by
        rw [← h0, oscWeightSemi_def]
        exact le_iSup₂ (f := fun s₁ s₂ ↦ ENNReal.ofReal (|f s₁ - f s₂| / (w s₁ + w s₂))) s s₀
      have hnonpos : |f s - f s₀| / (w s + w s₀) ≤ 0 :=
        ENNReal.ofReal_eq_zero.mp (le_antisymm hle zero_le)
      have hw_pos : 0 < w s + w s₀ := by linarith [hw s, hw s₀]
      have habs : |f s - f s₀| ≤ 0 := by simpa using (div_le_iff₀ hw_pos).mp hnonpos
      exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)
    · refine ⟨0, fun s ↦ False.elim (hne ⟨s⟩)⟩
  · rintro ⟨c, hc⟩
    rw [oscWeightSemi_def]
    simp [hc]

/-- Weighted total-variation IPM equals `ENNReal.ofReal (weightedTVDist w ν₁ ν₂)` when `1 ≤ w`
and `ν₁, ν₂ ∈ probWeightedSet S w`. -/
theorem ipmDist_ipmSetWeightedTV_eq_weightedTVDist {S : Type*} [MeasurableSpace S] {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {ν₁ ν₂ : Measure S} (hν₁ : ν₁ ∈ probWeightedSet S w)
    (hν₂ : ν₂ ∈ probWeightedSet S w) :
    ipmDist (ipmSetWeightedTV S w) ν₁ ν₂ = ENNReal.ofReal (weightedTVDist w ν₁ ν₂) := by
  have hmem₁ := mem_probWeightedSet_iff.mp hν₁
  have hmem₂ := mem_probWeightedSet_iff.mp hν₂
  have _ : IsProbabilityMeasure ν₁ := hmem₁.1
  have _ : IsProbabilityMeasure ν₂ := hmem₂.1
  have hle : ipmDist (ipmSetWeightedTV S w) ν₁ ν₂ ≤ ENNReal.ofReal (weightedTVDist w ν₁ ν₂) := by
    rw [ipmDist_le_iff]
    intro f hf
    have hne : Nonempty S := by
      by_contra h
      have h0 : (univ : Set S) = ∅ := univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
      have h1 : ν₁ univ = 1 := measure_univ
      rw [h0, measure_empty] at h1
      exact zero_ne_one h1
    obtain ⟨s₀⟩ := hne
    have hf' : oscWeightSemi w (f : S → ℝ) ≤ 1 := mem_ipmSetWeightedTV_iff.mp hf
    rw [oscWeightSemi_def] at hf'
    have hosc : ∀ s₁ s₂ : S, |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| ≤ w s₁ + w s₂ := fun s₁ s₂ ↦ by
      have hle1 : ENNReal.ofReal (|(f : S → ℝ) s₁ - (f : S → ℝ) s₂| / (w s₁ + w s₂)) ≤ 1 :=
        (le_iSup₂ (f := fun s₁ s₂ ↦
          ENNReal.ofReal (|(f : S → ℝ) s₁ - (f : S → ℝ) s₂| / (w s₁ + w s₂))) s₁ s₂).trans hf'
      rw [← ENNReal.ofReal_one] at hle1
      have hr : |(f : S → ℝ) s₁ - (f : S → ℝ) s₂| / (w s₁ + w s₂) ≤ 1 :=
        (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle1
      have hw_pos : 0 < w s₁ + w s₂ := by linarith [hw s₁, hw s₂]
      exact (div_le_one hw_pos).mp hr
    have hba : BddAbove (Set.range fun s ↦ (f : S → ℝ) s - w s) := by
      refine ⟨(f : S → ℝ) s₀ + w s₀, ?_⟩
      rintro _ ⟨s, rfl⟩
      linarith [(abs_le.mp (hosc s s₀)).2]
    set c : ℝ := sSup (Set.range fun s ↦ (f : S → ℝ) s - w s)
    have hg_bdd : ∀ s : S, |(f : S → ℝ) s - c| ≤ w s := fun s ↦ by
      have h1 : (f : S → ℝ) s - w s ≤ c := le_csSup hba ⟨s, rfl⟩
      have h2 : c ≤ (f : S → ℝ) s + w s := by
        refine csSup_le ⟨_, s₀, rfl⟩ ?_
        rintro _ ⟨s', rfl⟩
        linarith [(abs_le.mp (hosc s' s)).2]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hm_f : Measurable fun s ↦ (f : S → ℝ) s := mem_measurableWeightedSubmodule_iff.mp f.2
    have hint₁ : Integrable (fun s ↦ (f : S → ℝ) s) ν₁ := integrable_of_mem_probWeightedSet hν₁ hm_f
    have hint₂ : Integrable (fun s ↦ (f : S → ℝ) s) ν₂ := integrable_of_mem_probWeightedSet hν₂ hm_f
    have hdiff : ∫ s, (f : S → ℝ) s ∂ν₁ - ∫ s, (f : S → ℝ) s ∂ν₂ =
        ∫ s, ((f : S → ℝ) s - c) ∂ν₁ - ∫ s, ((f : S → ℝ) s - c) ∂ν₂ := by
      rw [integral_sub hint₁ (integrable_const c), integral_sub hint₂ (integrable_const c),
        integral_const, integral_const, smul_eq_mul, smul_eq_mul, probReal_univ, probReal_univ]
      ring
    have hwtv := abs_integral_sub_le_weightedTVDist hmem₁.2 hmem₂.2
      (hm_f.sub measurable_const) hg_bdd
    rw [hdiff]
    exact ENNReal.ofReal_le_ofReal hwtv
  refine le_antisymm hle ?_
  have hne_top : ipmDist (ipmSetWeightedTV S w) ν₁ ν₂ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hwtv_le : weightedTVDist w ν₁ ν₂ ≤ (ipmDist (ipmSetWeightedTV S w) ν₁ ν₂).toReal := by
    refine (weightedTVDist_le_iff hmem₁.2 hmem₂.2 ENNReal.toReal_nonneg).mpr fun h hm hbdd ↦ ?_
    let h' : WeightedSupFun S w := weightedSupFunOf h zero_le_one (fun s ↦ by simpa using hbdd s)
    have heq : (h' : S → ℝ) = h := funext fun s ↦ weightedSupFunOf_apply _ _ _ s
    have hm' : Measurable (h' : S → ℝ) := heq ▸ hm
    let h'' : measurableWeightedSubmodule S w := ⟨h', mem_measurableWeightedSubmodule_iff.mpr hm'⟩
    have hmem : h'' ∈ ipmSetWeightedTV S w := by
      rw [mem_ipmSetWeightedTV_iff, oscWeightSemi_def]
      refine iSup₂_le fun s₁ s₂ ↦ ?_
      have heq_s : ∀ s, (h'' : S → ℝ) s = h s := fun s ↦ congrFun heq s
      rw [heq_s s₁, heq_s s₂]
      have hw_pos : 0 < w s₁ + w s₂ := by linarith [hw s₁, hw s₂]
      calc ENNReal.ofReal (|h s₁ - h s₂| / (w s₁ + w s₂))
          ≤ ENNReal.ofReal 1 := by
            refine ENNReal.ofReal_le_ofReal ((div_le_one hw_pos).mpr ?_)
            calc |h s₁ - h s₂| ≤ |h s₁| + |h s₂| := abs_sub _ _
              _ ≤ w s₁ + w s₂ := add_le_add (hbdd s₁) (hbdd s₂)
        _ = 1 := ENNReal.ofReal_one
    have hipm := le_ipmDist (ν₁ := ν₁) (ν₂ := ν₂) hmem
    have heq'' : (fun s ↦ (h'' : S → ℝ) s) = h := heq
    rw [heq''] at hipm
    exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hipm
  exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mpr hwtv_le

end WeightedTVIPM

/-! ### 3. Weighted Distances Between MDP Models and Additive-Noise Kernel -/

section ModelDistances

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Pairwise policy cost distance
`ε_α(π, π̂) = sup_{s} |α₁ * c_π(s) + α₂ - ĉ_{π̂}(s)| / w(s)`. -/
def modelCostDistPair (M Mhat : MDP S A) (α₁ α₂ : ℝ) (w : S → ℝ)
    (π πhat : Kernel S A) : ℝ≥0∞ :=
  ⨆ s : S, ENNReal.ofReal (|α₁ * policyCost M π s + α₂ - policyCost Mhat πhat s| / w s)

/-- Definitional expansion of `modelCostDistPair`. -/
theorem modelCostDistPair_def (M Mhat : MDP S A) (α₁ α₂ : ℝ) (w : S → ℝ)
    (π πhat : Kernel S A) :
    modelCostDistPair M Mhat α₁ α₂ w π πhat =
      ⨆ s : S, ENNReal.ofReal (|α₁ * policyCost M π s + α₂ - policyCost Mhat πhat s| / w s) :=
  (rfl)

/-- Pairwise policy kernel IPM distance
`δ_F(π, π̂) = sup_{s} d_F(P_π(· | s), P̂_{π̂}(· | s)) / w(s)`. -/
def modelKernelDistPair (M Mhat : MDP S A) (w : S → ℝ)
    (F : Set (measurableWeightedSubmodule S w)) (π πhat : Kernel S A) : ℝ≥0∞ :=
  ⨆ s : S, ipmDist F (policyNextKernel M π s) (policyNextKernel Mhat πhat s) / ENNReal.ofReal (w s)

/-- Definitional expansion of `modelKernelDistPair`. -/
theorem modelKernelDistPair_def (M Mhat : MDP S A) (w : S → ℝ)
    (F : Set (measurableWeightedSubmodule S w)) (π πhat : Kernel S A) :
    modelKernelDistPair M Mhat w F π πhat =
      ⨆ s : S,
        ipmDist F (policyNextKernel M π s) (policyNextKernel Mhat πhat s) / ENNReal.ofReal (w s) :=
  (rfl)

/-- Maximal model cost distance
`ε_α^{max} = sup_{s, a} |α₁ * c(s, a) + α₂ - ĉ(s, a)| / w(s)`. -/
def modelCostDistMax (M Mhat : MDP S A) (α₁ α₂ : ℝ) (w : S → ℝ) : ℝ≥0∞ :=
  ⨆ (s : S) (a : A), ENNReal.ofReal (|α₁ * M.cost (s, a) + α₂ - Mhat.cost (s, a)| / w s)

/-- Definitional expansion of `modelCostDistMax`. -/
theorem modelCostDistMax_def (M Mhat : MDP S A) (α₁ α₂ : ℝ) (w : S → ℝ) :
    modelCostDistMax M Mhat α₁ α₂ w =
      ⨆ (s : S) (a : A), ENNReal.ofReal (|α₁ * M.cost (s, a) + α₂ - Mhat.cost (s, a)| / w s) :=
  (rfl)

/-- Maximal model kernel IPM distance
`δ_F^{max} = sup_{s, a} d_F(P(· | s, a), P̂(· | s, a)) / w(s)`. -/
def modelKernelDistMax (M Mhat : MDP S A) (w : S → ℝ)
    (F : Set (measurableWeightedSubmodule S w)) : ℝ≥0∞ :=
  ⨆ (s : S) (a : A), ipmDist F (M.kernel (s, a)) (Mhat.kernel (s, a)) / ENNReal.ofReal (w s)

/-- Definitional expansion of `modelKernelDistMax`. -/
theorem modelKernelDistMax_def (M Mhat : MDP S A) (w : S → ℝ)
    (F : Set (measurableWeightedSubmodule S w)) :
    modelKernelDistMax M Mhat w F =
      ⨆ (s : S) (a : A),
        ipmDist F (M.kernel (s, a)) (Mhat.kernel (s, a)) / ENNReal.ofReal (w s) :=
  (rfl)

end ModelDistances

section AdditiveNoise

/-- Stochastic transition kernel `(s, a) ↦ νN.map (fun η ↦ f (s, a) + η)` for additive-noise
dynamics `S_{t+1} = f(S_t, A_t) + N_t`. -/
def addNoiseKernel {E A : Type*} [Add E] [MeasurableSpace E] [MeasurableSpace A]
    (f : E × A → E) (hf : Measurable f) (νN : Measure E) : Kernel (E × A) E :=
  (Kernel.deterministic f hf ×ₖ Kernel.const (E × A) νN).map (fun p : E × E ↦ p.1 + p.2)

/-- Definitional expansion of `addNoiseKernel`. -/
theorem addNoiseKernel_def {E A : Type*} [Add E] [MeasurableSpace E] [MeasurableSpace A]
    (f : E × A → E) (hf : Measurable f) (νN : Measure E) :
    addNoiseKernel f hf νN =
      (Kernel.deterministic f hf ×ₖ Kernel.const (E × A) νN).map (fun p : E × E ↦ p.1 + p.2) :=
  (rfl)

/-- `addNoiseKernel f hf νN` is a Markov kernel whenever `νN` is a probability measure. -/
scoped instance instIsMarkovKernelAddNoiseKernel {E A : Type*} [Add E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableSpace A] (f : E × A → E) (hf : Measurable f)
    (νN : Measure E) [IsProbabilityMeasure νN] :
    IsMarkovKernel (addNoiseKernel f hf νN) := by
  rw [addNoiseKernel_def]
  exact Kernel.IsMarkovKernel.map _ measurable_add

/-- Evaluation of `addNoiseKernel f hf νN` at `(s, a)` is `νN.map (fun η ↦ f (s, a) + η)`. -/
@[simp]
theorem addNoiseKernel_apply {E A : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableSpace A] (f : E × A → E) (hf : Measurable f) (νN : Measure E) [SFinite νN]
    (s : E) (a : A) :
    addNoiseKernel f hf νN (s, a) = νN.map (fun η ↦ f (s, a) + η) := by
  rw [addNoiseKernel_def, Kernel.map_apply _ measurable_add, Kernel.prod_apply,
    Kernel.deterministic_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map measurable_add measurable_prodMk_left]
  rfl

/-- Wasserstein-1 distance between the additive-noise kernel `f(s, a) + N` and the Dirac law at
`f(s, a)` equals `𝔼[‖N‖]` (`main.tex:1250`). -/
theorem wassersteinEDist_addNoiseKernel_dirac {E A : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableSpace A]
    (f : E × A → E) (hf : Measurable f) (νN : Measure E) [IsProbabilityMeasure νN]
    (hνN : Integrable (fun η : E ↦ ‖η‖) νN)
    (hd : Measurable fun z : E × E ↦ edist z.1 z.2) (s : E) (a : A) :
    wassersteinEDist 1 (addNoiseKernel f hf νN (s, a)) (Measure.dirac (f (s, a))) =
      ENNReal.ofReal (∫ η, ‖η‖ ∂νN) := by
  rw [TauCeti.wassersteinEDist_dirac_right hd 1 (addNoiseKernel f hf νN (s, a)) (f (s, a)),
    addNoiseKernel_apply]
  have hm : Measurable (fun η : E ↦ f (s, a) + η) := measurable_const_add _
  have hsec : AEStronglyMeasurable (fun x : E ↦ edist x (f (s, a)))
      (νN.map (fun η : E ↦ f (s, a) + η)) :=
    (hd.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hcomp_sm : AEStronglyMeasurable
      ((fun x : E ↦ edist x (f (s, a))) ∘ fun η ↦ f (s, a) + η) νN :=
    ((hd.comp (measurable_id.prodMk measurable_const)).comp hm).aestronglyMeasurable
  rw [eLpNorm_map_measure hsec hm.aemeasurable, eLpNorm_one_eq_lintegral_eNorm hcomp_sm]
  have heq : (fun η : E ↦ ‖edist (f (s, a) + η) (f (s, a))‖ₑ) =
      fun η : E ↦ ENNReal.ofReal ‖η‖ := by
    funext η
    simp [edist_dist, dist_eq_norm, add_sub_cancel_left]
  simp only [Function.comp_def] at *
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal hνN (ae_of_all _ fun η ↦ norm_nonneg η)]

end AdditiveNoise

end Papers.arxiv_2402_08813

end
