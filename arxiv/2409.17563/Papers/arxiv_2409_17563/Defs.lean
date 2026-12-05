module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, "Translation-based
   completeness on compact intervals", arXiv:2409.17563, https://arxiv.org/abs/2409.17563v1, DOI:
   https://doi.org/10.1016/j.jat.2024.106104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-!
# Translation Systems, Function-Space Completeness, and Gaussian Generators

This module develops the foundational definitions and basic analytical properties for
translation-based completeness on compact intervals (`arXiv:2409.17563v1`):

1. **Translations and arithmetic progressions**: real shifts `translate`, translation systems
   `translateSet`, arithmetic progressions `arithProg`, span shift-invariance, and uniform
   discreteness `IsUniformlyDiscrete`.
2. **Compact-interval restrictions and completeness**: restriction maps `restrictContinuousMap`,
   `continuousMapToLp`, and `restrictLp` into `C(Set.Icc α β, ℂ)` and
   `MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`, completeness predicates
   `IsCompleteInContinuous` and `IsCompleteInLp`, uniform-approximation equivalence, the
   continuous-to-`L^p` density bridge, and uniform-limit topological-closure lemmas.
3. **Super-exponential decay and polynomial-Gaussian generators**: super-exponential decay
   `HasSuperExpDecay` along `Filter.cocompact ℝ`, centered Gaussians `gaussian`, polynomial-Gaussian
   products `polyGaussian`, integrability, nonvanishing, and the Gaussian shift factorization.
4. **Right half-plane and Cayley biholomorphism**: the open right half-plane `rightHalfPlane`, the
   Cayley transform `cayleyPhi` and its inverse `cayleyPhiInv`, holomorphicity, bijectivity onto
   `Metric.ball 0 1`, and the boundary-distance reciprocal bound on `(1, ∞)`.

## Main declarations

- `TranslateCompleteness.translate`, `TranslateCompleteness.translateSet`,
  `TranslateCompleteness.arithProg`, `TranslateCompleteness.IsUniformlyDiscrete`
- `TranslateCompleteness.restrictContinuousMap`, `TranslateCompleteness.translateContinuousSet`,
  `TranslateCompleteness.IsCompleteInContinuous`
- `TranslateCompleteness.continuousMapToLp`, `TranslateCompleteness.restrictLp`,
  `TranslateCompleteness.translateLpSet`, `TranslateCompleteness.IsCompleteInLp`,
  `TranslateCompleteness.IsCompleteInContinuous.isCompleteInLp`
- `TranslateCompleteness.HasSuperExpDecay`, `TranslateCompleteness.gaussian`,
  `TranslateCompleteness.polyGaussian`
- `TranslateCompleteness.rightHalfPlane`, `TranslateCompleteness.cayleyPhi`,
  `TranslateCompleteness.cayleyPhiInv`, `TranslateCompleteness.inv_le_one_sub_norm_cayleyPhi`

## Source correspondence

- `main.tex` (`arXiv:2409.17563v1`):
  - Section 1 (translation systems, uniform discreteness, completeness in $C(I)$ and $L^p(I)$,
    arithmetic progressions, super-exponential decay, polynomial-Gaussian generators):
    `translate`, `translateSet`, `arithProg`, `IsUniformlyDiscrete`, `restrictContinuousMap`,
    `translateContinuousSet`, `IsCompleteInContinuous`, `restrictLp`, `translateLpSet`,
    `IsCompleteInLp`, `HasSuperExpDecay`, `gaussian`, `polyGaussian`.
  - Section 2, `\label{eq:phi}` and Gaussian shift factorization: `rightHalfPlane`, `cayleyPhi`,
    `cayleyPhiInv`, `mapsTo_cayleyPhi`, `mapsTo_cayleyPhiInv`, `differentiableOn_cayleyPhi`,
    `differentiableOn_cayleyPhiInv`, `inv_le_one_sub_norm_cayleyPhi`, `gaussian_sub`.
  - Section 3 (shift-invariance and uniform convergence on compact intervals):
    `translate_mem_span_arithProg_zero`,
    `restrictContinuousMap_mem_topologicalClosure_of_tendstoUniformlyOn`,
    `restrictLp_mem_topologicalClosure_of_tendstoUniformlyOn`.

## Formalization Notes

None.
-/

public section

open scoped ENNReal

namespace TranslateCompleteness

/-! ### 1. Translations and arithmetic progressions -/

/-- Translation of a complex-valued function on `ℝ` by `s : ℝ`, sending `t` to `f (t - s)`. -/
def translate (s : ℝ) (f : ℝ → ℂ) : ℝ → ℂ :=
  fun t ↦ f (t - s)

/-- Definitional unfolding of `translate`. -/
theorem translate_def (s : ℝ) (f : ℝ → ℂ) : translate s f = fun t ↦ f (t - s) := by
  rfl

@[simp, grind =]
theorem translate_apply (s : ℝ) (f : ℝ → ℂ) (t : ℝ) : translate s f t = f (t - s) := by
  rfl

@[simp, grind =]
theorem translate_zero (f : ℝ → ℂ) : translate 0 f = f := by
  ext t
  simp

/-- Iterated translation satisfies `translate u (translate v f) = translate (u + v) f`. -/
theorem translate_add (u v : ℝ) (f : ℝ → ℂ) :
    translate u (translate v f) = translate (u + v) f := by
  ext t
  simp [sub_sub]

/-- Translation distributes over pointwise function addition. -/
@[simp, grind =]
theorem translate_add_fun (s : ℝ) (f g : ℝ → ℂ) :
    translate s (f + g) = translate s f + translate s g := by
  rfl

/-- Translation distributes over pointwise function subtraction. -/
@[simp, grind =]
theorem translate_sub_fun (s : ℝ) (f g : ℝ → ℂ) :
    translate s (f - g) = translate s f - translate s g := by
  rfl

/-- Translation commutes with scalar multiplication by `ℂ`. -/
@[simp, grind =]
theorem translate_smul (s : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    translate s (c • f) = c • translate s f := by
  rfl

/-- Translation commutes with pointwise negation. -/
@[simp, grind =]
theorem translate_neg_fun (s : ℝ) (f : ℝ → ℂ) :
    translate s (-f) = -translate s f := by
  rfl

/-- Translation distributes over finite sums of functions. -/
theorem translate_sum {ι : Type*} (s : ℝ) (I : Finset ι) (g : ι → ℝ → ℂ) :
    translate s (∑ i ∈ I, g i) = ∑ i ∈ I, translate s (g i) := by
  ext t
  simp

@[simp, grind =]
theorem translate_zero_fun (s : ℝ) : translate s (0 : ℝ → ℂ) = 0 := by
  rfl

/-- Translation by any fixed `s : ℝ` is injective on `ℝ → ℂ`. -/
theorem translate_injective (s : ℝ) : Function.Injective (translate s) := by
  intro f g h
  ext t
  have ht := congr_fun h (t + s)
  simpa only [translate_apply, add_sub_cancel_right] using ht

@[simp, grind =]
theorem translate_eq_zero_iff {s : ℝ} {f : ℝ → ℂ} : translate s f = 0 ↔ f = 0 :=
  ⟨fun h ↦ translate_injective s (h.trans (translate_zero_fun s).symm),
    fun h ↦ h ▸ translate_zero_fun s⟩

/-- A translate of a continuous function `f : ℝ → ℂ` is continuous. -/
@[fun_prop]
theorem Continuous.translate {f : ℝ → ℂ} (hf : Continuous f) (s : ℝ) :
    Continuous (translate s f) :=
  hf.comp (continuous_id.sub continuous_const)

/-- A translate of a `C^n` function `f : ℝ → ℂ` is `C^n`. -/
@[fun_prop]
theorem ContDiff.translate {n : WithTop ℕ∞} {f : ℝ → ℂ} (hf : ContDiff ℝ n f) (s : ℝ) :
    ContDiff ℝ n (translate s f) :=
  hf.comp (contDiff_id.sub contDiff_const)

/-- The system `{translate x f | x ∈ Λ}` of `Λ`-translates of `f : ℝ → ℂ`. -/
def translateSet (f : ℝ → ℂ) (Λ : Set ℝ) : Set (ℝ → ℂ) :=
  (fun x ↦ translate x f) '' Λ

/-- Definitional unfolding of `translateSet`. -/
theorem translateSet_def (f : ℝ → ℂ) (Λ : Set ℝ) :
    translateSet f Λ = (fun x ↦ translate x f) '' Λ := by
  rfl

@[simp, grind =]
theorem mem_translateSet_iff {f : ℝ → ℂ} {Λ : Set ℝ} {g : ℝ → ℂ} :
    g ∈ translateSet f Λ ↔ ∃ x ∈ Λ, translate x f = g := by
  rfl

/-- The translation system over the empty set is empty. -/
@[simp]
theorem translateSet_empty (f : ℝ → ℂ) : translateSet f ∅ = ∅ := by
  exact Set.image_empty _

/-- The translation system over a singleton `{x}` is `{translate x f}`. -/
@[simp]
theorem translateSet_singleton (f : ℝ → ℂ) (x : ℝ) :
    translateSet f {x} = {translate x f} := by
  exact Set.image_singleton

/-- Monotonicity of `translateSet` in the translation set `Λ`. -/
theorem translateSet_mono {Λ₁ Λ₂ : Set ℝ} (h : Λ₁ ⊆ Λ₂) (f : ℝ → ℂ) :
    translateSet f Λ₁ ⊆ translateSet f Λ₂ := by
  exact Set.image_mono h

/-- Every shift `x ∈ Λ` yields a generator `translate x f ∈ translateSet f Λ`. -/
theorem translate_mem_translateSet {f : ℝ → ℂ} {Λ : Set ℝ} {x : ℝ} (hx : x ∈ Λ) :
    translate x f ∈ translateSet f Λ :=
  ⟨x, hx, rfl⟩

/-- The arithmetic progression `aℤ + b = {a * k + b | k : ℤ}` in `ℝ`. -/
def arithProg (a b : ℝ) : Set ℝ :=
  Set.range (fun k : ℤ ↦ a * (k : ℝ) + b)

/-- Definitional unfolding of `arithProg`. -/
theorem arithProg_def (a b : ℝ) :
    arithProg a b = Set.range (fun k : ℤ ↦ a * (k : ℝ) + b) := by
  rfl

@[simp, grind =]
theorem mem_arithProg_iff {a b x : ℝ} :
    x ∈ arithProg a b ↔ ∃ k : ℤ, a * (k : ℝ) + b = x := by
  rfl

/-- The base point `b` belongs to the arithmetic progression `arithProg a b`. -/
theorem mem_arithProg_self (a b : ℝ) : b ∈ arithProg a b :=
  ⟨0, by simp⟩

/-- Adding an integer multiple `a * k` preserves membership in `arithProg a b`. -/
theorem add_mul_int_mem_arithProg {a b x : ℝ} (hx : x ∈ arithProg a b) (k : ℤ) :
    x + a * (k : ℝ) ∈ arithProg a b := by
  rcases hx with ⟨m, rfl⟩
  refine ⟨m + k, ?_⟩
  push_cast
  ring

/-- The `ℂ`-linear span of `translateSet F (arithProg a b)` is invariant under shifts by `a * k`
for all `k : ℤ`. -/
theorem translate_mem_span_arithProg {F g : ℝ → ℂ} {a b : ℝ}
    (hg : g ∈ Submodule.span ℂ (translateSet F (arithProg a b))) (k : ℤ) :
    translate (a * (k : ℝ)) g ∈ Submodule.span ℂ (translateSet F (arithProg a b)) := by
  induction hg using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨x, hx, rfl⟩
    rw [translate_add, add_comm (a * (k : ℝ)) x]
    exact Submodule.subset_span (translate_mem_translateSet (add_mul_int_mem_arithProg hx k))
  | zero =>
    simp
  | add u v _ _ hu hv =>
    rw [translate_add_fun]
    exact add_mem hu hv
  | smul c u _ hu =>
    rw [translate_smul]
    exact Submodule.smul_mem _ c hu

/-- The `ℂ`-linear span of `translateSet F (arithProg a 0)` is invariant under shifts by `a * k`
for all `k : ℤ`. -/
theorem translate_mem_span_arithProg_zero {F g : ℝ → ℂ} {a : ℝ}
    (hg : g ∈ Submodule.span ℂ (translateSet F (arithProg a 0))) (k : ℤ) :
    translate (a * (k : ℝ)) g ∈ Submodule.span ℂ (translateSet F (arithProg a 0)) :=
  translate_mem_span_arithProg hg k

/-- If `F` lies in the `ℂ`-linear span of `translateSet f (arithProg a b)`, then the `ℂ`-linear
span of `translateSet F (arithProg a 0)` is contained in `Submodule.span ℂ (translateSet f
(arithProg a b))`. -/
theorem span_translateSet_arithProg_zero_le {f F : ℝ → ℂ} {a b : ℝ}
    (hF : F ∈ Submodule.span ℂ (translateSet f (arithProg a b))) :
    Submodule.span ℂ (translateSet F (arithProg a 0)) ≤
      Submodule.span ℂ (translateSet f (arithProg a b)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  simpa only [add_zero, SetLike.mem_coe] using translate_mem_span_arithProg hF k

/-- A subset `Λ ⊆ ℝ` is uniformly discrete if distinct elements are separated by a uniform
positive constant `c > 0`. -/
def IsUniformlyDiscrete (Λ : Set ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → c ≤ |x - y|

/-- Definitional unfolding of `IsUniformlyDiscrete`. -/
theorem isUniformlyDiscrete_def (Λ : Set ℝ) :
    IsUniformlyDiscrete Λ ↔ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → c ≤ |x - y| := by
  rfl

@[simp, grind =]
theorem isUniformlyDiscrete_iff {Λ : Set ℝ} :
    IsUniformlyDiscrete Λ ↔ ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, x ≠ y → c ≤ |x - y| := by
  rfl

/-- Every non-degenerate arithmetic progression `aℤ + b` (`a ≠ 0`) is uniformly discrete. -/
theorem isUniformlyDiscrete_arithProg {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    IsUniformlyDiscrete (arithProg a b) := by
  refine ⟨|a|, abs_pos.mpr ha, ?_⟩
  rintro x ⟨m, rfl⟩ y ⟨n, rfl⟩ hxy
  have hmn : m - n ≠ 0 := by
    intro h
    apply hxy
    have hmn_eq : m = n := sub_eq_zero.mp h
    rw [hmn_eq]
  have hone : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
    have hz : (1 : ℤ) ≤ |m - n| := Int.one_le_abs hmn
    have hr : ((1 : ℤ) : ℝ) ≤ ((|m - n| : ℤ) : ℝ) := Int.cast_le.mpr hz
    simpa only [Int.cast_one, Int.cast_abs, Int.cast_sub] using hr
  have hdiff : a * (m : ℝ) + b - (a * (n : ℝ) + b) = a * ((m : ℝ) - (n : ℝ)) := by ring
  rw [hdiff, abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hone (abs_nonneg a)

/-! ### 2. Function-space restrictions and completeness on compact intervals -/

/-- Restriction of a continuous function `f : ℝ → ℂ` to the compact interval `Set.Icc α β` as a
bundled element of `C(Set.Icc α β, ℂ)`. -/
def restrictContinuousMap (α β : ℝ) {f : ℝ → ℂ} (hf : Continuous f) : C(Set.Icc α β, ℂ) :=
  ⟨fun t ↦ f t.1, hf.comp continuous_subtype_val⟩

/-- Definitional unfolding of `restrictContinuousMap`. -/
theorem restrictContinuousMap_def (α β : ℝ) {f : ℝ → ℂ} (hf : Continuous f) :
    restrictContinuousMap α β hf = ⟨fun t ↦ f t.1, hf.comp continuous_subtype_val⟩ := by
  rfl

@[simp, grind =]
theorem restrictContinuousMap_apply (α β : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    (t : Set.Icc α β) :
    restrictContinuousMap α β hf t = f t.1 := by
  rfl

/-- Restriction of the zero function to `C(Set.Icc α β, ℂ)` is `0`. -/
@[simp]
theorem restrictContinuousMap_zero (α β : ℝ)
    (h0 : Continuous (0 : ℝ → ℂ) := continuous_zero) :
    restrictContinuousMap α β h0 = 0 := by
  ext t
  simp

/-- Restriction to `C(Set.Icc α β, ℂ)` preserves addition. -/
theorem restrictContinuousMap_add (α β : ℝ) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hfg : Continuous (f + g) := hf.add hg) :
    restrictContinuousMap α β hfg =
      restrictContinuousMap α β hf + restrictContinuousMap α β hg := by
  ext t
  simp

/-- Restriction to `C(Set.Icc α β, ℂ)` preserves subtraction. -/
theorem restrictContinuousMap_sub (α β : ℝ) {f g : ℝ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (hfg : Continuous (f - g) := hf.sub hg) :
    restrictContinuousMap α β hfg =
      restrictContinuousMap α β hf - restrictContinuousMap α β hg := by
  ext t
  simp

/-- Restriction to `C(Set.Icc α β, ℂ)` preserves scalar multiplication. -/
theorem restrictContinuousMap_smul (α β : ℝ) (c : ℂ) {f : ℝ → ℂ} (hf : Continuous f)
    (hcf : Continuous (c • f) := continuous_const.smul hf) :
    restrictContinuousMap α β hcf = c • restrictContinuousMap α β hf := by
  ext t
  simp

/-- A finite sum of continuous functions `ℝ → ℂ` is continuous. -/
theorem continuous_sum_fun {ι : Type*} (I : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i, Continuous (g i)) : Continuous (∑ i ∈ I, g i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using continuous_zero
  | insert j s hjs ih =>
    simpa only [Finset.sum_insert hjs] using (hg j).add ih

/-- Restriction to `C(Set.Icc α β, ℂ)` preserves finite sums. -/
theorem restrictContinuousMap_sum {ι : Type*} (α β : ℝ) (I : Finset ι) {g : ι → ℝ → ℂ}
    (hg : ∀ i, Continuous (g i))
    (hsum : Continuous (∑ i ∈ I, g i) := continuous_sum_fun I hg) :
    restrictContinuousMap α β hsum = ∑ i ∈ I, restrictContinuousMap α β (hg i) := by
  ext t
  simp

/-- The set of restricted `Λ`-translates of a continuous function `f : ℝ → ℂ` in
`C(Set.Icc α β, ℂ)`. -/
def translateContinuousSet (α β : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (Λ : Set ℝ) :
    Set C(Set.Icc α β, ℂ) :=
  (fun x ↦ restrictContinuousMap α β (Continuous.translate hf x)) '' Λ

/-- Definitional unfolding of `translateContinuousSet`. -/
theorem translateContinuousSet_def (α β : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (Λ : Set ℝ) :
    translateContinuousSet α β f hf Λ =
      (fun x ↦ restrictContinuousMap α β (Continuous.translate hf x)) '' Λ := by
  rfl

@[simp, grind =]
theorem mem_translateContinuousSet_iff {α β : ℝ} {f : ℝ → ℂ} {hf : Continuous f} {Λ : Set ℝ}
    {g : C(Set.Icc α β, ℂ)} :
    g ∈ translateContinuousSet α β f hf Λ ↔
      ∃ x ∈ Λ, restrictContinuousMap α β (Continuous.translate hf x) = g := by
  rfl

/-- Monotonicity of `translateContinuousSet` in the translation set `Λ`. -/
theorem translateContinuousSet_mono {α β : ℝ} {f : ℝ → ℂ} {hf : Continuous f} {Λ₁ Λ₂ : Set ℝ}
    (hΛ : Λ₁ ⊆ Λ₂) :
    translateContinuousSet α β f hf Λ₁ ⊆ translateContinuousSet α β f hf Λ₂ := by
  exact Set.image_mono hΛ

/-- Every function in the `ℂ`-linear span of `translateSet f Λ` for continuous `f` is globally
continuous. -/
theorem continuous_of_mem_span_translateSet {f : ℝ → ℂ} (hf : Continuous f) {Λ : Set ℝ}
    {h : ℝ → ℂ} (hh : h ∈ Submodule.span ℂ (translateSet f Λ)) : Continuous h := by
  induction hh using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨x, _, rfl⟩
    exact Continuous.translate hf x
  | zero =>
    exact continuous_zero
  | add _ _ _ _ hu hv =>
    exact hu.add hv
  | smul _ _ _ hu =>
    exact continuous_const.smul hu

/-- Restricting any element `h ∈ Submodule.span ℂ (translateSet f Λ)` to `Set.Icc α β` lands in
`Submodule.span ℂ (translateContinuousSet α β f hf Λ)`. -/
theorem restrictContinuousMap_mem_span_translateSet (α β : ℝ) {f : ℝ → ℂ} (hf : Continuous f)
    {Λ : Set ℝ} {h : ℝ → ℂ} (hh_mem : h ∈ Submodule.span ℂ (translateSet f Λ))
    (hh : Continuous h) :
    restrictContinuousMap α β hh ∈ Submodule.span ℂ (translateContinuousSet α β f hf Λ) := by
  induction hh_mem using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨x, hx, rfl⟩
    exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero =>
    rw [restrictContinuousMap_zero]
    exact zero_mem _
  | add u v hu_mem hv_mem ihu ihv =>
    have hu_cont : Continuous u := continuous_of_mem_span_translateSet hf hu_mem
    have hv_cont : Continuous v := continuous_of_mem_span_translateSet hf hv_mem
    rw [restrictContinuousMap_add α β hu_cont hv_cont hh]
    exact add_mem (ihu hu_cont) (ihv hv_cont)
  | smul c u hu_mem ihu =>
    have hu_cont : Continuous u := continuous_of_mem_span_translateSet hf hu_mem
    rw [restrictContinuousMap_smul α β c hu_cont hh]
    exact Submodule.smul_mem _ c (ihu hu_cont)

/-- Identification of `Submodule.span ℂ (translateContinuousSet α β f hf Λ)` with the restriction
image of `Submodule.span ℂ (translateSet f Λ)`. -/
theorem span_translateContinuousSet_eq_image (α β : ℝ) (f : ℝ → ℂ) (hf : Continuous f)
    (Λ : Set ℝ) :
    (Submodule.span ℂ (translateContinuousSet α β f hf Λ) : Set C(Set.Icc α β, ℂ)) =
      {g : C(Set.Icc α β, ℂ) | ∃ (h : ℝ → ℂ) (hh : h ∈ Submodule.span ℂ (translateSet f Λ)),
        restrictContinuousMap α β (continuous_of_mem_span_translateSet hf hh) = g} := by
  ext g
  constructor
  · intro hg
    induction hg using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨x, hx, rfl⟩
      exact ⟨translate x f, Submodule.subset_span (translate_mem_translateSet hx), rfl⟩
    | zero =>
      exact ⟨0, zero_mem _, restrictContinuousMap_zero α β _⟩
    | add u v _ _ ihu ihv =>
      rcases ihu with ⟨h₁, hh₁, rfl⟩
      rcases ihv with ⟨h₂, hh₂, rfl⟩
      exact ⟨h₁ + h₂, add_mem hh₁ hh₂, restrictContinuousMap_add α β _ _ _⟩
    | smul c u _ ihu =>
      rcases ihu with ⟨h₁, hh₁, rfl⟩
      exact ⟨c • h₁, Submodule.smul_mem _ c hh₁, restrictContinuousMap_smul α β c _ _⟩
  · rintro ⟨h, hh, rfl⟩
    exact restrictContinuousMap_mem_span_translateSet α β hf hh
      (continuous_of_mem_span_translateSet hf hh)

/-- Completeness of the `Λ`-translates of a continuous function `f : ℝ → ℂ` in the Banach space
`C(Set.Icc α β, ℂ)`. -/
def IsCompleteInContinuous (α β : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (Λ : Set ℝ) : Prop :=
  (Submodule.span ℂ (translateContinuousSet α β f hf Λ)).topologicalClosure = ⊤

/-- Definitional unfolding of `IsCompleteInContinuous`. -/
theorem isCompleteInContinuous_def (α β : ℝ) (f : ℝ → ℂ) (hf : Continuous f) (Λ : Set ℝ) :
    IsCompleteInContinuous α β f hf Λ ↔
      (Submodule.span ℂ (translateContinuousSet α β f hf Λ)).topologicalClosure = ⊤ := by
  rfl

@[simp, grind =]
theorem isCompleteInContinuous_iff {α β : ℝ} {f : ℝ → ℂ} {hf : Continuous f} {Λ : Set ℝ} :
    IsCompleteInContinuous α β f hf Λ ↔
      (Submodule.span ℂ (translateContinuousSet α β f hf Λ)).topologicalClosure = ⊤ := by
  rfl

/-- Completeness in `C(Set.Icc α β, ℂ)` is monotone in the translation set `Λ`. -/
theorem IsCompleteInContinuous.mono {α β : ℝ} {f : ℝ → ℂ} {hf : Continuous f} {Λ₁ Λ₂ : Set ℝ}
    (hΛ : Λ₁ ⊆ Λ₂) (h : IsCompleteInContinuous α β f hf Λ₁) :
    IsCompleteInContinuous α β f hf Λ₂ := by
  rw [isCompleteInContinuous_iff] at h ⊢
  apply top_unique
  rw [← h]
  exact Submodule.topologicalClosure_mono
    (Submodule.span_mono (translateContinuousSet_mono hΛ))

/-- If `F ∈ Submodule.span ℂ (translateSet f (arithProg a b))` generates a complete `aℤ`-system in
`C(Set.Icc α β, ℂ)`, then `translateSet f (arithProg a b)` is complete in `C(Set.Icc α β, ℂ)`. -/
theorem IsCompleteInContinuous.of_mem_span_arithProg {α β a b : ℝ} {f F : ℝ → ℂ}
    {hf : Continuous f} {hF : Continuous F}
    (hF_mem : F ∈ Submodule.span ℂ (translateSet f (arithProg a b)))
    (hcomp : IsCompleteInContinuous α β F hF (arithProg a 0)) :
    IsCompleteInContinuous α β f hf (arithProg a b) := by
  rw [isCompleteInContinuous_iff] at hcomp ⊢
  apply top_unique
  rw [← hcomp]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  have hk : translate (a * (k : ℝ) + 0) F ∈ Submodule.span ℂ (translateSet f (arithProg a b)) := by
    simpa only [add_zero] using translate_mem_span_arithProg hF_mem k
  exact restrictContinuousMap_mem_span_translateSet α β hf hk (Continuous.translate hF _)

/-- Completeness of `translateSet f Λ` in `C(Set.Icc α β, ℂ)` is equivalent to uniform
approximation of every `g : C(Set.Icc α β, ℂ)` on `Set.Icc α β` within any `ε > 0` by elements of
`Submodule.span ℂ (translateSet f Λ)`. -/
theorem isCompleteInContinuous_iff_forall_approx {α β : ℝ} {f : ℝ → ℂ} {hf : Continuous f}
    {Λ : Set ℝ} :
    IsCompleteInContinuous α β f hf Λ ↔
      ∀ g : C(Set.Icc α β, ℂ), ∀ ε : ℝ, 0 < ε →
        ∃ h ∈ Submodule.span ℂ (translateSet f Λ), ∀ t : Set.Icc α β, ‖g t - h t.1‖ ≤ ε := by
  rw [isCompleteInContinuous_iff, Submodule.eq_top_iff']
  constructor
  · intro hcomp g ε hε
    have hg : g ∈ closure
        (Submodule.span ℂ (translateContinuousSet α β f hf Λ) : Set C(Set.Icc α β, ℂ)) :=
      hcomp g
    rcases Metric.mem_closure_iff.mp hg ε hε with ⟨k, hk, hdist⟩
    rw [span_translateContinuousSet_eq_image] at hk
    rcases hk with ⟨h, hh, rfl⟩
    refine ⟨h, hh, fun t ↦ ?_⟩
    have hnorm : ‖g - restrictContinuousMap α β
        (continuous_of_mem_span_translateSet hf hh)‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact hdist.le
    exact (ContinuousMap.norm_coe_le_norm _ t).trans hnorm
  · intro happrox g
    change g ∈ closure
      (Submodule.span ℂ (translateContinuousSet α β f hf Λ) : Set C(Set.Icc α β, ℂ))
    rw [Metric.mem_closure_iff]
    intro ε hε
    rcases happrox g (ε / 2) (half_pos hε) with ⟨h, hh, hbound⟩
    let k := restrictContinuousMap α β (continuous_of_mem_span_translateSet hf hh)
    refine ⟨k, restrictContinuousMap_mem_span_translateSet α β hf hh _, ?_⟩
    rw [dist_eq_norm]
    have hle : ‖g - k‖ ≤ ε / 2 :=
      (ContinuousMap.norm_le _ (half_pos hε).le).mpr hbound
    linarith

/-- Zero-extension of `g : C(Set.Icc α β, ℂ)` from `Set.Icc α β` to `ℝ`. -/
private noncomputable def extendIccZero (α β : ℝ) (g : C(Set.Icc α β, ℂ)) : ℝ → ℂ :=
  Function.extend Subtype.val g 0

private lemma measurable_extendIccZero (α β : ℝ) (g : C(Set.Icc α β, ℂ)) :
    Measurable (extendIccZero α β g) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_extend
    g.continuous.measurable measurable_const

private lemma extendIccZero_of_mem {α β : ℝ} (g : C(Set.Icc α β, ℂ)) {t : ℝ}
    (ht : t ∈ Set.Icc α β) :
    extendIccZero α β g t = g ⟨t, ht⟩ :=
  Subtype.val_injective.extend_apply g 0 ⟨t, ht⟩

private lemma norm_extendIccZero_le (α β : ℝ) (g : C(Set.Icc α β, ℂ)) (t : ℝ) :
    ‖extendIccZero α β g t‖ ≤ ‖g‖ := by
  by_cases ht : t ∈ Set.Icc α β
  · rw [extendIccZero_of_mem g ht]
    exact g.norm_coe_le_norm ⟨t, ht⟩
  · have hnot : ¬ ∃ x : Set.Icc α β, x.1 = t := by
      rintro ⟨x, rfl⟩
      exact ht x.2
    rw [extendIccZero, Function.extend_apply' _ _ _ hnot, Pi.zero_apply, norm_zero]
    exact norm_nonneg g

private lemma memLp_extendIccZero (α β : ℝ) (p : ℝ≥0∞) (g : C(Set.Icc α β, ℂ)) :
    MeasureTheory.MemLp (extendIccZero α β g) p
      (MeasureTheory.volume.restrict (Set.Icc α β)) :=
  MeasureTheory.MemLp.of_bound (measurable_extendIccZero α β g).aestronglyMeasurable ‖g‖
    (Filter.Eventually.of_forall (norm_extendIccZero_le α β g))

/-- Canonical continuous linear map sending `g : C(Set.Icc α β, ℂ)` to its equivalence class in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`. -/
noncomputable def continuousMapToLp (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    C(Set.Icc α β, ℂ) →L[ℂ]
      MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_extendIccZero α β p g).toLp (extendIccZero α β g)
      map_add' := fun g₁ g₂ ↦ by
        rw [MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (memLp_extendIccZero α β p (g₁ + g₂)),
          MeasureTheory.Lp.coeFn_add
            ((memLp_extendIccZero α β p g₁).toLp (extendIccZero α β g₁))
            ((memLp_extendIccZero α β p g₂).toLp (extendIccZero α β g₂)),
          MeasureTheory.MemLp.coeFn_toLp (memLp_extendIccZero α β p g₁),
          MeasureTheory.MemLp.coeFn_toLp (memLp_extendIccZero α β p g₂),
          MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht₁₂ ht_add ht₁ ht₂ ht_mem
        rw [ht₁₂, ht_add, Pi.add_apply, ht₁, ht₂, extendIccZero_of_mem _ ht_mem,
          extendIccZero_of_mem _ ht_mem, extendIccZero_of_mem _ ht_mem, ContinuousMap.add_apply]
      map_smul' := fun c g ↦ by
        rw [RingHom.id_apply, MeasureTheory.Lp.ext_iff]
        filter_upwards [MeasureTheory.MemLp.coeFn_toLp (memLp_extendIccZero α β p (c • g)),
          MeasureTheory.Lp.coeFn_smul c
            ((memLp_extendIccZero α β p g).toLp (extendIccZero α β g)),
          MeasureTheory.MemLp.coeFn_toLp (memLp_extendIccZero α β p g),
          MeasureTheory.ae_restrict_mem measurableSet_Icc] with t htc ht_smul ht ht_mem
        rw [htc, ht_smul, Pi.smul_apply, ht, extendIccZero_of_mem _ ht_mem,
          extendIccZero_of_mem _ ht_mem, ContinuousMap.smul_apply] }
    ((MeasureTheory.measureUnivNNReal
      (MeasureTheory.volume.restrict (Set.Icc α β)) : ℝ) ^ p.toReal⁻¹)
    (fun g ↦ by
      change ‖(memLp_extendIccZero α β p g).toLp (extendIccZero α β g)‖ ≤ _
      refine MeasureTheory.Lp.norm_le_of_ae_bound (norm_nonneg g) ?_
      filter_upwards [MeasureTheory.MemLp.coeFn_toLp (memLp_extendIccZero α β p g)] with t ht
      rw [ht]
      exact norm_extendIccZero_le α β g t)

/-- Almost-everywhere evaluation of `continuousMapToLp α β p g` on `Set.Icc α β`. -/
theorem coeFn_continuousMapToLp (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (g : C(Set.Icc α β, ℂ)) :
    ∀ᵐ t ∂MeasureTheory.volume.restrict (Set.Icc α β),
      ∀ ht : t ∈ Set.Icc α β, (continuousMapToLp α β p g : ℝ → ℂ) t = g ⟨t, ht⟩ := by
  filter_upwards [MeasureTheory.MemLp.coeFn_toLp (memLp_extendIccZero α β p g)] with t ht hm
  exact ht.trans (extendIccZero_of_mem g hm)

/-- For `1 ≤ p < ∞`, the canonical inclusion `continuousMapToLp α β p` has dense range in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`. -/
theorem denseRange_continuousMapToLp (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    DenseRange (continuousMapToLp α β p) := by
  let μ := MeasureTheory.volume.restrict (Set.Icc α β)
  refine (BoundedContinuousFunction.toLp_denseRange ℂ μ ℂ hp).mono ?_
  rintro _ ⟨h, rfl⟩
  refine ⟨restrictContinuousMap α β h.continuous, ?_⟩
  rw [MeasureTheory.Lp.ext_iff]
  filter_upwards [coeFn_continuousMapToLp α β p (restrictContinuousMap α β h.continuous),
    BoundedContinuousFunction.coeFn_toLp p μ ℂ h,
    MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht₁ ht₂ ht_mem
  rw [ht₁ ht_mem, restrictContinuousMap_apply, ht₂]

/-- Restriction of a continuous function `f : ℝ → ℂ` to
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`. -/
noncomputable def restrictLp (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℝ → ℂ}
    (hf : Continuous f) :
    MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β)) :=
  continuousMapToLp α β p (restrictContinuousMap α β hf)

/-- Definitional unfolding of `restrictLp`. -/
theorem restrictLp_def (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℝ → ℂ} (hf : Continuous f) :
    restrictLp α β p hf = continuousMapToLp α β p (restrictContinuousMap α β hf) := by
  rfl

/-- Almost-everywhere identification of `restrictLp α β p hf` with `f` under
`MeasureTheory.volume.restrict (Set.Icc α β)`. -/
theorem coeFn_restrictLp (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℝ → ℂ}
    (hf : Continuous f) :
    (restrictLp α β p hf : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc α β)] f := by
  filter_upwards [coeFn_continuousMapToLp α β p (restrictContinuousMap α β hf),
    MeasureTheory.ae_restrict_mem measurableSet_Icc] with t ht ht_mem
  exact ht ht_mem

/-- Restriction of the zero function to `Lp` is `0`. -/
@[simp]
theorem restrictLp_zero (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (h0 : Continuous (0 : ℝ → ℂ) := continuous_zero) :
    restrictLp α β p h0 = 0 := by
  simp [restrictLp_def]

/-- Restriction to `Lp` preserves addition. -/
theorem restrictLp_add (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfg : Continuous (f + g) := hf.add hg) :
    restrictLp α β p hfg = restrictLp α β p hf + restrictLp α β p hg := by
  rw [restrictLp_def, restrictContinuousMap_add α β hf hg hfg, map_add,
    ← restrictLp_def, ← restrictLp_def]

/-- Restriction to `Lp` preserves subtraction. -/
theorem restrictLp_sub (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hfg : Continuous (f - g) := hf.sub hg) :
    restrictLp α β p hfg = restrictLp α β p hf - restrictLp α β p hg := by
  rw [restrictLp_def, restrictContinuousMap_sub α β hf hg hfg, map_sub,
    ← restrictLp_def, ← restrictLp_def]

/-- Restriction to `Lp` preserves scalar multiplication. -/
theorem restrictLp_smul (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℂ) {f : ℝ → ℂ}
    (hf : Continuous f) (hcf : Continuous (c • f) := continuous_const.smul hf) :
    restrictLp α β p hcf = c • restrictLp α β p hf := by
  rw [restrictLp_def, restrictContinuousMap_smul α β c hf hcf, map_smul, ← restrictLp_def]

/-- Restriction to `Lp` preserves finite sums. -/
theorem restrictLp_sum {ι : Type*} (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (I : Finset ι)
    {g : ι → ℝ → ℂ} (hg : ∀ i, Continuous (g i))
    (hsum : Continuous (∑ i ∈ I, g i) := continuous_sum_fun I hg) :
    restrictLp α β p hsum = ∑ i ∈ I, restrictLp α β p (hg i) := by
  rw [restrictLp_def, restrictContinuousMap_sum α β I hg hsum, map_sum]
  rfl

/-- The set of restricted `Λ`-translates of a continuous function `f : ℝ → ℂ` in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`. -/
noncomputable def translateLpSet (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℂ)
    (hf : Continuous f) (Λ : Set ℝ) :
    Set (MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))) :=
  (continuousMapToLp α β p) '' (translateContinuousSet α β f hf Λ)

/-- Definitional unfolding of `translateLpSet`. -/
theorem translateLpSet_def (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℂ)
    (hf : Continuous f) (Λ : Set ℝ) :
    translateLpSet α β p f hf Λ =
      (continuousMapToLp α β p) '' (translateContinuousSet α β f hf Λ) := by
  rfl

@[simp, grind =]
theorem mem_translateLpSet_iff {α β : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℂ}
    {hf : Continuous f} {Λ : Set ℝ}
    {v : MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))} :
    v ∈ translateLpSet α β p f hf Λ ↔
      ∃ x ∈ Λ, restrictLp α β p (Continuous.translate hf x) = v := by
  simp [translateLpSet_def, translateContinuousSet_def, restrictLp_def]

/-- Monotonicity of `translateLpSet` in the translation set `Λ`. -/
theorem translateLpSet_mono {α β : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℂ}
    {hf : Continuous f} {Λ₁ Λ₂ : Set ℝ} (hΛ : Λ₁ ⊆ Λ₂) :
    translateLpSet α β p f hf Λ₁ ⊆ translateLpSet α β p f hf Λ₂ :=
  Set.image_mono (translateContinuousSet_mono hΛ)

/-- Identification of `Submodule.span ℂ (translateLpSet α β p f hf Λ)` as the image of
`Submodule.span ℂ (translateContinuousSet α β f hf Λ)` under `continuousMapToLp α β p`. -/
theorem span_translateLpSet_eq_map (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℂ)
    (hf : Continuous f) (Λ : Set ℝ) :
    Submodule.span ℂ (translateLpSet α β p f hf Λ) =
      (Submodule.span ℂ (translateContinuousSet α β f hf Λ)).map
        (continuousMapToLp α β p).toLinearMap :=
  (LinearMap.map_span (continuousMapToLp α β p).toLinearMap
    (translateContinuousSet α β f hf Λ)).symm

/-- Restricting any element `h ∈ Submodule.span ℂ (translateSet f Λ)` to `Lp` lands in
`Submodule.span ℂ (translateLpSet α β p f hf Λ)`. -/
theorem restrictLp_mem_span_translateLpSet (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {f : ℝ → ℂ}
    (hf : Continuous f) {Λ : Set ℝ} {h : ℝ → ℂ}
    (hh_mem : h ∈ Submodule.span ℂ (translateSet f Λ)) (hh : Continuous h) :
    restrictLp α β p hh ∈ Submodule.span ℂ (translateLpSet α β p f hf Λ) := by
  rw [span_translateLpSet_eq_map]
  exact ⟨restrictContinuousMap α β hh,
    restrictContinuousMap_mem_span_translateSet α β hf hh_mem hh, rfl⟩

/-- Completeness of the `Λ`-translates of a continuous function `f : ℝ → ℂ` in the Banach space
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))`. -/
def IsCompleteInLp (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℂ) (hf : Continuous f)
    (Λ : Set ℝ) : Prop :=
  (Submodule.span ℂ (translateLpSet α β p f hf Λ)).topologicalClosure = ⊤

/-- Definitional unfolding of `IsCompleteInLp`. -/
theorem isCompleteInLp_def (α β : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ℝ → ℂ) (hf : Continuous f)
    (Λ : Set ℝ) :
    IsCompleteInLp α β p f hf Λ ↔
      (Submodule.span ℂ (translateLpSet α β p f hf Λ)).topologicalClosure = ⊤ := by
  rfl

@[simp, grind =]
theorem isCompleteInLp_iff {α β : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℂ}
    {hf : Continuous f} {Λ : Set ℝ} :
    IsCompleteInLp α β p f hf Λ ↔
      (Submodule.span ℂ (translateLpSet α β p f hf Λ)).topologicalClosure = ⊤ := by
  rfl

/-- Completeness in `Lp` is monotone in the translation set `Λ`. -/
theorem IsCompleteInLp.mono {α β : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℝ → ℂ}
    {hf : Continuous f} {Λ₁ Λ₂ : Set ℝ} (hΛ : Λ₁ ⊆ Λ₂) (h : IsCompleteInLp α β p f hf Λ₁) :
    IsCompleteInLp α β p f hf Λ₂ := by
  rw [isCompleteInLp_iff] at h ⊢
  apply top_unique
  rw [← h]
  exact Submodule.topologicalClosure_mono (Submodule.span_mono (translateLpSet_mono hΛ))

/-- If `F ∈ Submodule.span ℂ (translateSet f (arithProg a b))` generates a complete `aℤ`-system in
`Lp`, then `translateSet f (arithProg a b)` is complete in `Lp`. -/
theorem IsCompleteInLp.of_mem_span_arithProg {α β a b : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f F : ℝ → ℂ} {hf : Continuous f} {hF : Continuous F}
    (hF_mem : F ∈ Submodule.span ℂ (translateSet f (arithProg a b)))
    (hcomp : IsCompleteInLp α β p F hF (arithProg a 0)) :
    IsCompleteInLp α β p f hf (arithProg a b) := by
  rw [isCompleteInLp_iff] at hcomp ⊢
  apply top_unique
  rw [← hcomp]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
  rintro _ ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, rfl⟩
  have hk : translate (a * (k : ℝ) + 0) F ∈ Submodule.span ℂ (translateSet f (arithProg a b)) := by
    simpa only [add_zero] using translate_mem_span_arithProg hF_mem k
  exact restrictLp_mem_span_translateLpSet α β p hf hk (Continuous.translate hF _)

/-- Completeness of `translateSet f Λ` in `C(Set.Icc α β, ℂ)` implies completeness in
`MeasureTheory.Lp ℂ p (MeasureTheory.volume.restrict (Set.Icc α β))` for all `1 ≤ p < ∞`. -/
theorem IsCompleteInContinuous.isCompleteInLp {α β : ℝ} (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {f : ℝ → ℂ} {hf : Continuous f} {Λ : Set ℝ} (h : IsCompleteInContinuous α β f hf Λ) :
    IsCompleteInLp α β p f hf Λ := by
  rw [isCompleteInContinuous_iff] at h
  rw [isCompleteInLp_iff, span_translateLpSet_eq_map, Submodule.eq_top_iff']
  have hdense_dom : Dense
      (Submodule.span ℂ (translateContinuousSet α β f hf Λ) : Set C(Set.Icc α β, ℂ)) := by
    intro g
    have hg : g ∈ (Submodule.span ℂ (translateContinuousSet α β f hf Λ)).topologicalClosure := by
      rw [h]
      trivial
    exact hg
  have hdense_img : Dense
      ((continuousMapToLp α β p) ''
        (Submodule.span ℂ (translateContinuousSet α β f hf Λ) : Set C(Set.Icc α β, ℂ))) :=
    (denseRange_continuousMapToLp α β p hp).dense_image
      (continuousMapToLp α β p).continuous hdense_dom
  intro v
  exact hdense_img v

/-- If a sequence `A : ℕ → ℝ → ℂ` in `Submodule.span ℂ (translateSet F Λ)` converges uniformly to
a continuous function `g` on `Set.Icc α β`, then `restrictContinuousMap α β hg` belongs to the
topological closure of `Submodule.span ℂ (translateContinuousSet α β F hF Λ)`. -/
theorem restrictContinuousMap_mem_topologicalClosure_of_tendstoUniformlyOn {α β : ℝ}
    {F : ℝ → ℂ} (hF : Continuous F) {Λ : Set ℝ} {A : ℕ → ℝ → ℂ}
    (hA : ∀ n, A n ∈ Submodule.span ℂ (translateSet F Λ)) {g : ℝ → ℂ} (hg : Continuous g)
    (hunif : TendstoUniformlyOn A g Filter.atTop (Set.Icc α β)) :
    restrictContinuousMap α β hg ∈
      (Submodule.span ℂ (translateContinuousSet α β F hF Λ)).topologicalClosure := by
  have hmem : ∀ n, restrictContinuousMap α β
      (continuous_of_mem_span_translateSet hF (hA n)) ∈
      Submodule.span ℂ (translateContinuousSet α β F hF Λ) := fun n ↦
    restrictContinuousMap_mem_span_translateSet α β hF (hA n)
      (continuous_of_mem_span_translateSet hF (hA n))
  have htend : Filter.Tendsto
      (fun n ↦ restrictContinuousMap α β (continuous_of_mem_span_translateSet hF (hA n)))
      Filter.atTop (nhds (restrictContinuousMap α β hg)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
    rw [dist_eq_norm]
    have hle : ‖restrictContinuousMap α β (continuous_of_mem_span_translateSet hF (hA n)) -
        restrictContinuousMap α β hg‖ ≤ ε / 2 := by
      refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun t ↦ ?_
      have ht := hn t.1 t.2
      rw [dist_comm, dist_eq_norm] at ht
      exact ht.le
    linarith
  exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- If a sequence `A : ℕ → ℝ → ℂ` in `Submodule.span ℂ (translateSet F Λ)` converges uniformly to
a continuous function `g` on `Set.Icc α β`, then `restrictLp α β p hg` belongs to the topological
closure of `Submodule.span ℂ (translateLpSet α β p F hF Λ)`. -/
theorem restrictLp_mem_topologicalClosure_of_tendstoUniformlyOn {α β : ℝ} (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {F : ℝ → ℂ} (hF : Continuous F) {Λ : Set ℝ} {A : ℕ → ℝ → ℂ}
    (hA : ∀ n, A n ∈ Submodule.span ℂ (translateSet F Λ)) {g : ℝ → ℂ} (hg : Continuous g)
    (hunif : TendstoUniformlyOn A g Filter.atTop (Set.Icc α β)) :
    restrictLp α β p hg ∈
      (Submodule.span ℂ (translateLpSet α β p F hF Λ)).topologicalClosure := by
  have hcont :=
    restrictContinuousMap_mem_topologicalClosure_of_tendstoUniformlyOn hF hA hg hunif
  rw [span_translateLpSet_eq_map]
  exact image_closure_subset_closure_image (continuousMapToLp α β p).continuous
    ⟨restrictContinuousMap α β hg, hcont, rfl⟩

/-! ### 3. Super-exponential decay and polynomial-Gaussian generators -/

private lemma tendsto_abs_cocompact_atTop :
    Filter.Tendsto (fun x : ℝ ↦ |x|) (Filter.cocompact ℝ) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  rw [Filter.Eventually, Filter.mem_cocompact]
  refine ⟨Set.Icc (-R) R, isCompact_Icc, fun x hx ↦ ?_⟩
  by_contra hlt
  exact hx (abs_le.mp (lt_of_not_ge hlt).le)

private lemma tendsto_sub_cocompact (s : ℝ) :
    Filter.Tendsto (fun x : ℝ ↦ x - s) (Filter.cocompact ℝ) (Filter.cocompact ℝ) := by
  rw [Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact]
  intro K hK
  refine ⟨(fun y : ℝ ↦ y + s) '' K, hK.image (continuous_id.add continuous_const), ?_⟩
  intro x hx hxs
  exact hx ⟨x - s, hxs, sub_add_cancel x s⟩

/-- Super-exponential decay of `f : ℝ → ℂ`: for every `γ : ℝ`, `f x * exp (γ * |x|) → 0` along
`Filter.cocompact ℝ`. -/
def HasSuperExpDecay (f : ℝ → ℂ) : Prop :=
  ∀ γ : ℝ, Filter.Tendsto (fun x : ℝ ↦ f x * Complex.exp ((γ : ℂ) * ((|x| : ℝ) : ℂ)))
    (Filter.cocompact ℝ) (nhds 0)

/-- Definitional unfolding of `HasSuperExpDecay`. -/
theorem hasSuperExpDecay_def (f : ℝ → ℂ) :
    HasSuperExpDecay f ↔
      ∀ γ : ℝ, Filter.Tendsto (fun x : ℝ ↦ f x * Complex.exp ((γ : ℂ) * ((|x| : ℝ) : ℂ)))
        (Filter.cocompact ℝ) (nhds 0) := by
  rfl

/-- Characterization of `HasSuperExpDecay` in terms of real norms `‖f x‖ * exp (γ * |x|)`. -/
theorem hasSuperExpDecay_iff_norm {f : ℝ → ℂ} :
    HasSuperExpDecay f ↔
      ∀ γ : ℝ, Filter.Tendsto (fun x : ℝ ↦ ‖f x‖ * Real.exp (γ * |x|))
        (Filter.cocompact ℝ) (nhds 0) := by
  rw [hasSuperExpDecay_def]
  refine forall_congr' fun γ ↦ ?_
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine Filter.tendsto_congr fun x ↦ ?_
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp, Complex.ofReal_re]

/-- The zero function has super-exponential decay. -/
@[simp]
theorem hasSuperExpDecay_zero : HasSuperExpDecay 0 := by
  intro γ
  simp

/-- Super-exponential decay is closed under pointwise addition. -/
theorem HasSuperExpDecay.add {f g : ℝ → ℂ} (hf : HasSuperExpDecay f) (hg : HasSuperExpDecay g) :
    HasSuperExpDecay (f + g) := by
  intro γ
  simpa only [Pi.add_apply, add_mul, zero_add] using (hf γ).add (hg γ)

/-- Super-exponential decay is closed under multiplication by a complex constant. -/
theorem HasSuperExpDecay.const_mul {f : ℝ → ℂ} (hf : HasSuperExpDecay f) (c : ℂ) :
    HasSuperExpDecay (fun x ↦ c * f x) := by
  intro γ
  simpa only [mul_assoc, mul_zero] using (hf γ).const_mul c

/-- Super-exponential decay is closed under scalar multiplication by `ℂ`. -/
theorem HasSuperExpDecay.smul {f : ℝ → ℂ} (hf : HasSuperExpDecay f) (c : ℂ) :
    HasSuperExpDecay (c • f) :=
  hf.const_mul c

/-- Super-exponential decay is closed under pointwise negation. -/
theorem HasSuperExpDecay.neg {f : ℝ → ℂ} (hf : HasSuperExpDecay f) :
    HasSuperExpDecay (-f) := by
  intro γ
  simpa only [Pi.neg_apply, neg_mul, neg_zero] using (hf γ).neg

/-- Super-exponential decay is closed under pointwise subtraction. -/
theorem HasSuperExpDecay.sub {f g : ℝ → ℂ} (hf : HasSuperExpDecay f) (hg : HasSuperExpDecay g) :
    HasSuperExpDecay (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Super-exponential decay is invariant under translation. -/
theorem HasSuperExpDecay.translate {f : ℝ → ℂ} (hf : HasSuperExpDecay f) (s : ℝ) :
    HasSuperExpDecay (translate s f) := by
  rw [hasSuperExpDecay_iff_norm] at hf ⊢
  intro γ
  have hcomp : Filter.Tendsto (fun x : ℝ ↦ ‖f (x - s)‖ * Real.exp (|γ| * |x - s|))
      (Filter.cocompact ℝ) (nhds 0) :=
    (hf |γ|).comp (tendsto_sub_cocompact s)
  have hshift : Filter.Tendsto
      (fun x : ℝ ↦ (‖f (x - s)‖ * Real.exp (|γ| * |x - s|)) * Real.exp (|γ| * |s|))
      (Filter.cocompact ℝ) (nhds 0) := by
    simpa only [zero_mul] using hcomp.mul_const (Real.exp (|γ| * |s|))
  refine squeeze_zero (fun x ↦ by positivity) (fun x ↦ ?_) hshift
  rw [translate_apply, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.exp_add, Real.exp_le_exp]
  have htri : |x| ≤ |x - s| + |s| := by
    simpa only [sub_add_cancel] using abs_add_le (x - s) s
  calc
    γ * |x| ≤ |γ| * |x| := mul_le_mul_of_nonneg_right (le_abs_self γ) (abs_nonneg x)
    _ ≤ |γ| * (|x - s| + |s|) := mul_le_mul_of_nonneg_left htri (abs_nonneg γ)
    _ = |γ| * |x - s| + |γ| * |s| := mul_add |γ| |x - s| |s|

/-- Centered Gaussian `t ↦ exp (-c * t ^ 2)` on `ℝ` with parameter `c : ℝ`. -/
noncomputable def gaussian (c : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2)

/-- Definitional unfolding of `gaussian`. -/
theorem gaussian_def (c : ℝ) :
    gaussian c = fun t : ℝ ↦ Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2) := by
  rfl

@[simp, grind =]
theorem gaussian_apply (c t : ℝ) :
    gaussian c t = Complex.exp (-(c : ℂ) * (t : ℂ) ^ 2) := by
  rfl

/-- Pointwise norm of `gaussian c t`. -/
theorem norm_gaussian (c t : ℝ) : ‖gaussian c t‖ = Real.exp (-c * t ^ 2) := by
  simpa only [gaussian_apply, Complex.ofReal_re] using norm_cexp_neg_mul_sq (c : ℂ) t

/-- Continuity of `gaussian c` on `ℝ`. -/
@[fun_prop]
theorem continuous_gaussian (c : ℝ) : Continuous (gaussian c) := by
  rw [gaussian_def]
  fun_prop

/-- Shift factorization `gaussian c (t - s) = gaussian c t * exp (2 c t s) * gaussian c s`. -/
theorem gaussian_sub (c t s : ℝ) :
    gaussian c (t - s) =
      gaussian c t * Complex.exp (2 * (c : ℂ) * (t : ℂ) * (s : ℂ)) * gaussian c s := by
  simp only [gaussian_apply, Complex.ofReal_sub, ← Complex.exp_add]
  congr 1
  ring

/-- Product `t ↦ q(t) * exp (-c * t ^ 2)` of a complex polynomial `q` with `gaussian c`. -/
noncomputable def polyGaussian (q : Polynomial ℂ) (c : ℝ) (t : ℝ) : ℂ :=
  q.eval (t : ℂ) * gaussian c t

/-- Definitional unfolding of `polyGaussian`. -/
theorem polyGaussian_def (q : Polynomial ℂ) (c : ℝ) :
    polyGaussian q c = fun t : ℝ ↦ q.eval (t : ℂ) * gaussian c t := by
  rfl

@[simp, grind =]
theorem polyGaussian_apply (q : Polynomial ℂ) (c t : ℝ) :
    polyGaussian q c t = q.eval (t : ℂ) * gaussian c t := by
  rfl

private lemma continuous_eval_ofReal (q : Polynomial ℂ) :
    Continuous (fun t : ℝ ↦ q.eval (t : ℂ)) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    exact hp.add hr
  | monomial k a =>
    simp only [Polynomial.eval_monomial]
    fun_prop

/-- Continuity of `polyGaussian q c` on `ℝ`. -/
@[fun_prop]
theorem continuous_polyGaussian (q : Polynomial ℂ) (c : ℝ) :
    Continuous (polyGaussian q c) :=
  (continuous_eval_ofReal q).mul (continuous_gaussian c)

private lemma hasSuperExpDecay_pow_gaussian {c : ℝ} (hc : 0 < c) (k : ℕ) :
    HasSuperExpDecay (fun x : ℝ ↦ (x : ℂ) ^ k * gaussian c x) := by
  rw [hasSuperExpDecay_iff_norm]
  intro γ
  have hexp : Filter.Tendsto (fun u : ℝ ↦ Real.exp (-(1 / 2) * u)) Filter.atTop (nhds 0) := by
    have hneg : Filter.Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * u) Filter.atTop Filter.atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) Filter.tendsto_id
    exact Real.tendsto_exp_atBot.comp hneg
  have hlim_u : Filter.Tendsto
      (fun u : ℝ ↦ u ^ (k : ℝ) * Real.exp (-(c / 2) * u ^ 2))
      Filter.atTop (nhds 0) :=
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (half_pos hc) (k : ℝ)).isBigO.trans_tendsto hexp
  have hlim_abs : Filter.Tendsto
      (fun x : ℝ ↦ |x| ^ (k : ℝ) * Real.exp (-(c / 2) * |x| ^ 2))
      (Filter.cocompact ℝ) (nhds 0) :=
    hlim_u.comp tendsto_abs_cocompact_atTop
  refine squeeze_zero' (Filter.Eventually.of_forall fun x ↦ by positivity) ?_ hlim_abs
  have hev : ∀ᶠ x : ℝ in Filter.cocompact ℝ, (2 * |γ|) / c ≤ |x| :=
    tendsto_abs_cocompact_atTop.eventually (Filter.eventually_ge_atTop ((2 * |γ|) / c))
  filter_upwards [hev] with x hx
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, norm_gaussian, mul_assoc,
    ← Real.exp_add, Real.rpow_natCast, sq_abs]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (abs_nonneg x) k)
  have hmul : 2 * |γ| ≤ |x| * c := (div_le_iff₀ hc).mp hx
  have hγ : γ * |x| ≤ (c / 2) * x ^ 2 := by
    calc
      γ * |x| ≤ |γ| * |x| := mul_le_mul_of_nonneg_right (le_abs_self γ) (abs_nonneg x)
      _ ≤ (c / 2) * |x| * |x| := by
        nlinarith [abs_nonneg x]
      _ = (c / 2) * |x| ^ 2 := by ring
      _ = (c / 2) * x ^ 2 := by rw [sq_abs]
  linarith

/-- For `c > 0` and every polynomial `q : Polynomial ℂ`, `polyGaussian q c` has super-exponential
decay. -/
theorem hasSuperExpDecay_polyGaussian {c : ℝ} (hc : 0 < c) (q : Polynomial ℂ) :
    HasSuperExpDecay (polyGaussian q c) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    have heq : polyGaussian (p + r) c = polyGaussian p c + polyGaussian r c := by
      ext t
      simp [polyGaussian_apply, add_mul]
    rw [heq]
    exact hp.add hr
  | monomial k a =>
    have heq : polyGaussian (Polynomial.monomial k a) c =
        fun t : ℝ ↦ a * ((t : ℂ) ^ k * gaussian c t) := by
      ext t
      simp [polyGaussian_apply, mul_assoc]
    rw [heq]
    exact (hasSuperExpDecay_pow_gaussian hc k).const_mul a

/-- For `c > 0` and every polynomial `q : Polynomial ℂ`, `polyGaussian q c` is Lebesgue integrable
on `ℝ`. -/
theorem integrable_polyGaussian {c : ℝ} (hc : 0 < c) (q : Polynomial ℂ) :
    MeasureTheory.Integrable (polyGaussian q c) MeasureTheory.volume := by
  have hdecay : Filter.Tendsto (fun x : ℝ ↦ ‖polyGaussian q (c / 2) x‖)
      (Filter.cocompact ℝ) (nhds 0) := by
    have h0 := (hasSuperExpDecay_iff_norm.mp (hasSuperExpDecay_polyGaussian (half_pos hc) q)) 0
    simpa only [zero_mul, Real.exp_zero, mul_one] using h0
  have hK : ∀ᶠ x : ℝ in Filter.cocompact ℝ, ‖polyGaussian q (c / 2) x‖ ≤ 1 := by
    filter_upwards [hdecay.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hx
    exact hx.le
  rw [Filter.Eventually, Filter.mem_cocompact] at hK
  rcases hK with ⟨K, hK_compact, hK_sub⟩
  have hcont_norm : Continuous (fun x : ℝ ↦ ‖polyGaussian q (c / 2) x‖) :=
    (continuous_polyGaussian q (c / 2)).norm
  rcases hK_compact.bddAbove_image hcont_norm.continuousOn with ⟨M, hM⟩
  let B : ℝ := max (max M 1) 0
  have hbound : ∀ x : ℝ, ‖polyGaussian q c x‖ ≤ B * Real.exp (-(c / 2) * x ^ 2) := by
    intro x
    have hfact : ‖polyGaussian q c x‖ =
        ‖polyGaussian q (c / 2) x‖ * Real.exp (-(c / 2) * x ^ 2) := by
      rw [polyGaussian_apply, polyGaussian_apply, norm_mul, norm_mul, norm_gaussian,
        norm_gaussian, mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [hfact]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases hxK : x ∈ K
    · exact (hM ⟨x, hxK, rfl⟩).trans ((le_max_left M 1).trans (le_max_left _ 0))
    · have hx1 : ‖polyGaussian q (c / 2) x‖ ≤ 1 := hK_sub hxK
      exact hx1.trans ((le_max_right M 1).trans (le_max_left _ 0))
  exact ((integrable_exp_neg_mul_sq (half_pos hc)).const_mul B).mono'
    (continuous_polyGaussian q c).aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

/-- If `q` is a nonzero polynomial, then `polyGaussian q c` is not identically zero on `ℝ`. -/
theorem polyGaussian_ne_zero {q : Polynomial ℂ} (hq : q ≠ 0) (c : ℝ) :
    polyGaussian q c ≠ 0 := by
  intro hzero
  have hsub : Set.range (Complex.ofReal : ℝ → ℂ) ⊆ (q.roots.toFinset : Set ℂ) := by
    rintro z ⟨t, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot]
    have ht : polyGaussian q c t = 0 := congr_fun hzero t
    rw [polyGaussian_apply, gaussian_apply] at ht
    exact (mul_eq_zero.mp ht).resolve_right (Complex.exp_ne_zero _)
  exact (Set.infinite_range_of_injective Complex.ofReal_injective)
    (q.roots.toFinset.finite_toSet.subset hsub)

/-! ### 4. Right half-plane and Cayley biholomorphism -/

/-- The open right half-plane `{z : ℂ | 0 < z.re}`. -/
def rightHalfPlane : Set ℂ :=
  {z : ℂ | 0 < z.re}

/-- Definitional unfolding of `rightHalfPlane`. -/
theorem rightHalfPlane_def : rightHalfPlane = {z : ℂ | 0 < z.re} := by
  rfl

@[simp, grind =]
theorem mem_rightHalfPlane_iff {z : ℂ} : z ∈ rightHalfPlane ↔ 0 < z.re := by
  rfl

/-- A real number `x : ℝ` coerced to `ℂ` lies in `rightHalfPlane` if and only if `0 < x`. -/
theorem mem_rightHalfPlane_ofReal_iff {x : ℝ} : (x : ℂ) ∈ rightHalfPlane ↔ 0 < x := by
  simp [mem_rightHalfPlane_iff]

/-- The Cayley map `z ↦ (z - 1) / (z + 1)` sending `rightHalfPlane` onto `Metric.ball 0 1`. -/
noncomputable def cayleyPhi (z : ℂ) : ℂ :=
  (z - 1) / (z + 1)

/-- Definitional unfolding of `cayleyPhi`. -/
theorem cayleyPhi_def (z : ℂ) : cayleyPhi z = (z - 1) / (z + 1) := by
  rfl

@[simp, grind =]
theorem cayleyPhi_apply (z : ℂ) : cayleyPhi z = (z - 1) / (z + 1) := by
  rfl

/-- The inverse Cayley map `w ↦ (1 + w) / (1 - w)` sending `Metric.ball 0 1` onto
`rightHalfPlane`. -/
noncomputable def cayleyPhiInv (w : ℂ) : ℂ :=
  (1 + w) / (1 - w)

/-- Definitional unfolding of `cayleyPhiInv`. -/
theorem cayleyPhiInv_def (w : ℂ) : cayleyPhiInv w = (1 + w) / (1 - w) := by
  rfl

@[simp, grind =]
theorem cayleyPhiInv_apply (w : ℂ) : cayleyPhiInv w = (1 + w) / (1 - w) := by
  rfl

private lemma add_one_ne_zero_of_mem_rightHalfPlane {z : ℂ} (hz : z ∈ rightHalfPlane) :
    z + 1 ≠ 0 := by
  intro h
  have hre := congr_arg Complex.re h
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
  linarith [mem_rightHalfPlane_iff.mp hz]

private lemma one_sub_ne_zero_of_mem_ball {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    1 - w ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hw
  intro h
  have hw1 : w = 1 := (sub_eq_zero.mp h).symm
  rw [hw1, norm_one] at hw
  exact lt_irrefl 1 hw

/-- `cayleyPhi` maps `rightHalfPlane` into the open unit disk `Metric.ball 0 1`. -/
theorem mapsTo_cayleyPhi : Set.MapsTo cayleyPhi rightHalfPlane (Metric.ball 0 1) := by
  intro z hz
  have hz_re : 0 < z.re := mem_rightHalfPlane_iff.mp hz
  rw [Metric.mem_ball, dist_zero_right, cayleyPhi_apply, norm_div]
  have hden_pos : 0 < ‖z + 1‖ := norm_pos_iff.mpr (add_one_ne_zero_of_mem_rightHalfPlane hz)
  rw [div_lt_one hden_pos]
  have hsq : ‖z - 1‖ ^ 2 < ‖z + 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, Complex.add_re, Complex.add_im, sub_zero, add_zero]
    nlinarith
  nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]

/-- `cayleyPhiInv` maps the open unit disk `Metric.ball 0 1` into `rightHalfPlane`. -/
theorem mapsTo_cayleyPhiInv : Set.MapsTo cayleyPhiInv (Metric.ball 0 1) rightHalfPlane := by
  intro w hw
  have hw_norm : ‖w‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hw
  have hw_sq : Complex.normSq w < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  have hden_pos : 0 < Complex.normSq (1 - w) :=
    Complex.normSq_pos.mpr (one_sub_ne_zero_of_mem_ball hw)
  rw [mem_rightHalfPlane_iff, cayleyPhiInv_apply, Complex.div_re, ← add_div]
  have hnum : (1 + w).re * (1 - w).re + (1 + w).im * (1 - w).im = 1 - Complex.normSq w := by
    simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.add_im, Complex.one_im,
      Complex.sub_im, Complex.normSq_apply, zero_add, zero_sub]
    ring
  rw [hnum]
  exact div_pos (by linarith) hden_pos

/-- `cayleyPhi` is complex-differentiable on `rightHalfPlane`. -/
theorem differentiableOn_cayleyPhi : DifferentiableOn ℂ cayleyPhi rightHalfPlane :=
  (differentiableOn_id.sub (differentiableOn_const 1)).div
    (differentiableOn_id.add (differentiableOn_const 1))
    (fun _ hz ↦ add_one_ne_zero_of_mem_rightHalfPlane hz)

/-- `cayleyPhiInv` is complex-differentiable on `Metric.ball 0 1`. -/
theorem differentiableOn_cayleyPhiInv : DifferentiableOn ℂ cayleyPhiInv (Metric.ball 0 1) :=
  ((differentiableOn_const 1).add differentiableOn_id).div
    ((differentiableOn_const 1).sub differentiableOn_id)
    (fun _ hw ↦ one_sub_ne_zero_of_mem_ball hw)

/-- Left-inverse identity `cayleyPhiInv (cayleyPhi z) = z` on `rightHalfPlane`. -/
theorem cayleyPhiInv_cayleyPhi {z : ℂ} (hz : z ∈ rightHalfPlane) :
    cayleyPhiInv (cayleyPhi z) = z := by
  have hz1 : z + 1 ≠ 0 := add_one_ne_zero_of_mem_rightHalfPlane hz
  have hsub : 1 - (z - 1) / (z + 1) ≠ 0 := one_sub_ne_zero_of_mem_ball (mapsTo_cayleyPhi hz)
  simp only [cayleyPhi_apply, cayleyPhiInv_apply]
  field_simp
  ring

/-- Right-inverse identity `cayleyPhi (cayleyPhiInv w) = w` on `Metric.ball 0 1`. -/
theorem cayleyPhi_cayleyPhiInv {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    cayleyPhi (cayleyPhiInv w) = w := by
  have hw1 : 1 - w ≠ 0 := one_sub_ne_zero_of_mem_ball hw
  have hadd : (1 + w) / (1 - w) + 1 ≠ 0 :=
    add_one_ne_zero_of_mem_rightHalfPlane (mapsTo_cayleyPhiInv hw)
  simp only [cayleyPhi_apply, cayleyPhiInv_apply]
  field_simp
  ring

/-- `cayleyPhi` is injective on `rightHalfPlane`. -/
theorem injOn_cayleyPhi : Set.InjOn cayleyPhi rightHalfPlane := by
  intro z₁ hz₁ z₂ hz₂ h
  rw [← cayleyPhiInv_cayleyPhi hz₁, ← cayleyPhiInv_cayleyPhi hz₂, h]

/-- For real `x > 1`, `1 / x ≤ 1 - ‖cayleyPhi (x : ℂ)‖`. -/
theorem inv_le_one_sub_norm_cayleyPhi {x : ℝ} (hx : 1 < x) :
    1 / x ≤ 1 - ‖cayleyPhi (x : ℂ)‖ := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hx1 : 0 < x + 1 := by linarith
  have hcast : cayleyPhi (x : ℂ) = (((x - 1) / (x + 1) : ℝ) : ℂ) := by
    simp [cayleyPhi_apply]
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hx1.le)]
  have hsub : 1 - (x - 1) / (x + 1) = 2 / (x + 1) := by
    field_simp
    ring
  rw [hsub, div_le_div_iff₀ hx0 hx1]
  linarith

end TranslateCompleteness
