module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milos Micovic, Branko Malesevic,
   "Jordan-Type Inequalities and Stratification", arXiv:2403.19693 (v2),
   https://arxiv.org/abs/2403.19693v2, DOI: https://doi.org/10.3390/axioms13040262. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Order.Monotone.Defs

import PaperLib.Analysis.Calculus.MonotoneRatio.LHopital
import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Stratified Families, Monotone L'Hôpital Bridges, and Jordan-Type Families

This module sets up the foundational definitions and auxiliary lemmas for the formalization of
Miloš Mićović and Branko Malešević, *"Jordan-Type Inequalities and Stratification"*
(`arXiv:2403.19693v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_19693.IncreasinglyStratifiedOn`,
  `Papers.arxiv_2403_19693.DecreasinglyStratifiedOn`,
  `Papers.arxiv_2403_19693.supAbsError`,
  `Papers.arxiv_2403_19693.IsMinimaxApproximantOn`: stratified families of functions and their
  minimax approximants on an interval.
* `Papers.arxiv_2403_19693.strictMonoOn_div_of_tendsto_left`,
  `Papers.arxiv_2403_19693.strictAntiOn_div_of_tendsto_left`,
  `Papers.arxiv_2403_19693.strictMonoOn_div_of_tendsto_right`,
  `Papers.arxiv_2403_19693.strictAntiOn_div_of_tendsto_right`: open-interval one-sided limit
  versions of the monotone form of L'Hôpital's rule.
* `Papers.arxiv_2403_19693.sinPoly`, `Papers.arxiv_2403_19693.cosPoly`,
  `Papers.arxiv_2403_19693.sinPoly_even_lt_sin`, `Papers.arxiv_2403_19693.sin_lt_sinPoly_odd`,
  `Papers.arxiv_2403_19693.cosPoly_even_lt_cos`,
  `Papers.arxiv_2403_19693.cos_lt_cosPoly_odd`: alternating Maclaurin polynomial bounds for
  `Real.sin` and `Real.cos` on `(0, ∞)`.
* `Papers.arxiv_2403_19693.sincNumer₁`, `Papers.arxiv_2403_19693.sincNumer₂`,
  `Papers.arxiv_2403_19693.sincNumer₃`, `Papers.arxiv_2403_19693.sincNumer₄`,
  `Papers.arxiv_2403_19693.deriv_sinc_of_ne_zero`,
  `Papers.arxiv_2403_19693.iteratedDeriv_two_sinc_of_ne_zero`,
  `Papers.arxiv_2403_19693.iteratedDeriv_three_sinc_of_ne_zero`,
  `Papers.arxiv_2403_19693.iteratedDeriv_four_sinc_of_ne_zero`: closed-form numerators and
  iterated derivative formulas for `Real.sinc` away from `0`.
* `Papers.arxiv_2403_19693.jordanPhi`, `Papers.arxiv_2403_19693.coeffA`,
  `Papers.arxiv_2403_19693.coeffB`, `Papers.arxiv_2403_19693.jordanPhiA`,
  `Papers.arxiv_2403_19693.jordanPhiB`: the two-parameter Jordan-type family `φ_{p, q}` and
  one-parameter subfamilies `φ_{A(q), q}` and `φ_{B(q), q}`.
* `Papers.arxiv_2403_19693.jordanPhi_decreasinglyStratified_param`,
  `Papers.arxiv_2403_19693.jordanPhi_decreasinglyStratified_exp`: decreasing stratification of
  `φ_{p, q}` in `p` and `q`.
* `Papers.arxiv_2403_19693.jordanPhiA_decreasinglyStratified`,
  `Papers.arxiv_2403_19693.jordanPhiB_increasinglyStratified`: stratification of `φ_{A(q), q}`
  and `φ_{B(q), q}` with respect to `q`.

## Source correspondence

* `arXiv.TeX`:
  - Section 2 (lines 227–249): `IncreasinglyStratifiedOn`, `DecreasinglyStratifiedOn`,
    `supAbsError`, `IsMinimaxApproximantOn`.
  - Lemma 1: `strictMonoOn_div_of_tendsto_left` and companions.
  - Lemma 2: `jordanPhi`, `jordanPhi_decreasinglyStratified_param`,
    `jordanPhi_decreasinglyStratified_exp`.
  - Lemma 3: `coeffA`, `coeffB`, `jordanPhiA`, `jordanPhiB`,
    `jordanPhiA_decreasinglyStratified`, `jordanPhiB_increasinglyStratified`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Nat Topology

namespace Papers.arxiv_2403_19693

/-! ### Stratified Families of Functions and Minimax Approximants -/

/-- A family of functions `F : ℝ → ℝ → ℝ` indexed by `p ∈ J` is increasingly stratified on `I`
if `p ↦ F p x` is strictly increasing on `J` for every `x ∈ I`. -/
def IncreasinglyStratifiedOn (F : ℝ → ℝ → ℝ) (J I : Set ℝ) : Prop :=
  ∀ x ∈ I, StrictMonoOn (fun p ↦ F p x) J

/-- Definitional unfolding of `IncreasinglyStratifiedOn`. -/
theorem increasinglyStratifiedOn_def (F : ℝ → ℝ → ℝ) (J I : Set ℝ) :
    IncreasinglyStratifiedOn F J I ↔ ∀ x ∈ I, StrictMonoOn (fun p ↦ F p x) J := by
  rw [IncreasinglyStratifiedOn]

/-- Characterization of `IncreasinglyStratifiedOn` as an equivalence `p₁ < p₂ ↔ F p₁ x < F p₂ x`
on `J` for each `x ∈ I`. -/
@[simp]
theorem increasinglyStratifiedOn_iff {F : ℝ → ℝ → ℝ} {J I : Set ℝ} :
    IncreasinglyStratifiedOn F J I ↔
      ∀ x ∈ I, ∀ p₁ ∈ J, ∀ p₂ ∈ J, p₁ < p₂ ↔ F p₁ x < F p₂ x := by
  rw [IncreasinglyStratifiedOn]
  refine ⟨fun h x hx p₁ hp₁ p₂ hp₂ ↦ ⟨fun hlt ↦ h x hx hp₁ hp₂ hlt, fun hlt ↦ ?_⟩,
    fun h x hx p₁ hp₁ p₂ hp₂ hlt ↦ (h x hx p₁ hp₁ p₂ hp₂).mp hlt⟩
  rcases lt_trichotomy p₁ p₂ with hlt' | rfl | hgt
  · exact hlt'
  · exact (lt_irrefl _ hlt).elim
  · exact ((h x hx hp₂ hp₁ hgt).asymm hlt).elim

/-- A family of functions `F : ℝ → ℝ → ℝ` indexed by `p ∈ J` is decreasingly stratified on `I`
if `p ↦ F p x` is strictly decreasing on `J` for every `x ∈ I`. -/
def DecreasinglyStratifiedOn (F : ℝ → ℝ → ℝ) (J I : Set ℝ) : Prop :=
  ∀ x ∈ I, StrictAntiOn (fun p ↦ F p x) J

/-- Definitional unfolding of `DecreasinglyStratifiedOn`. -/
theorem decreasinglyStratifiedOn_def (F : ℝ → ℝ → ℝ) (J I : Set ℝ) :
    DecreasinglyStratifiedOn F J I ↔ ∀ x ∈ I, StrictAntiOn (fun p ↦ F p x) J := by
  rw [DecreasinglyStratifiedOn]

/-- Characterization of `DecreasinglyStratifiedOn` as an equivalence `p₁ < p₂ ↔ F p₂ x < F p₁ x`
on `J` for each `x ∈ I`. -/
@[simp]
theorem decreasinglyStratifiedOn_iff {F : ℝ → ℝ → ℝ} {J I : Set ℝ} :
    DecreasinglyStratifiedOn F J I ↔
      ∀ x ∈ I, ∀ p₁ ∈ J, ∀ p₂ ∈ J, p₁ < p₂ ↔ F p₂ x < F p₁ x := by
  rw [DecreasinglyStratifiedOn]
  refine ⟨fun h x hx p₁ hp₁ p₂ hp₂ ↦ ⟨fun hlt ↦ h x hx hp₁ hp₂ hlt, fun hlt ↦ ?_⟩,
    fun h x hx p₁ hp₁ p₂ hp₂ hlt ↦ (h x hx p₁ hp₁ p₂ hp₂).mp hlt⟩
  rcases lt_trichotomy p₁ p₂ with hlt' | rfl | hgt
  · exact hlt'
  · exact (lt_irrefl _ hlt).elim
  · exact ((h x hx hp₂ hp₁ hgt).asymm hlt).elim

/-- Uniform supremum error `d(p) = sup_{x ∈ I} |F p x|` of a function family on `I`. -/
noncomputable def supAbsError (F : ℝ → ℝ → ℝ) (I : Set ℝ) (p : ℝ) : ℝ :=
  sSup ((fun x ↦ |F p x|) '' I)

/-- Definitional unfolding of `supAbsError`. -/
theorem supAbsError_def (F : ℝ → ℝ → ℝ) (I : Set ℝ) (p : ℝ) :
    supAbsError F I p = sSup ((fun x ↦ |F p x|) '' I) := by
  rw [supAbsError]

/-- Pointwise bound `|F p x| ≤ supAbsError F I p` when `|F p ·|` is bounded above on `I`. -/
theorem abs_le_supAbsError {F : ℝ → ℝ → ℝ} {I : Set ℝ} {p x : ℝ}
    (hbdd : BddAbove ((fun y ↦ |F p y|) '' I)) (hx : x ∈ I) :
    |F p x| ≤ supAbsError F I p := by
  rw [supAbsError_def]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper bound `supAbsError F I p ≤ C` from a uniform pointwise bound on nonempty `I`. -/
theorem supAbsError_le {F : ℝ → ℝ → ℝ} {I : Set ℝ} {p C : ℝ}
    (hne : I.Nonempty) (hbound : ∀ x ∈ I, |F p x| ≤ C) :
    supAbsError F I p ≤ C := by
  rw [supAbsError_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hbound x hx

/-- Nonnegativity of `supAbsError F I p` when `I` is nonempty and bounded above. -/
theorem supAbsError_nonneg {F : ℝ → ℝ → ℝ} {I : Set ℝ} {p : ℝ}
    (hne : I.Nonempty) (hbdd : BddAbove ((fun y ↦ |F p y|) '' I)) :
    0 ≤ supAbsError F I p := by
  obtain ⟨x, hx⟩ := hne
  exact (abs_nonneg _).trans (abs_le_supAbsError hbdd hx)

/-- `F p₀` is a minimax approximant of the family `F` over `p ∈ J` on `I` if `p₀ ∈ J`, each
`|F p ·|` is bounded above on `I`, and `p₀` minimizes `supAbsError F I` over `J`. -/
def IsMinimaxApproximantOn (F : ℝ → ℝ → ℝ) (J I : Set ℝ) (p₀ : ℝ) : Prop :=
  p₀ ∈ J ∧ (∀ p ∈ J, BddAbove ((fun x ↦ |F p x|) '' I)) ∧
    ∀ p ∈ J, supAbsError F I p₀ ≤ supAbsError F I p

/-- Characterization of `IsMinimaxApproximantOn` including infimum attainment. -/
theorem isMinimaxApproximantOn_iff {F : ℝ → ℝ → ℝ} {J I : Set ℝ} {p₀ : ℝ}
    (hI : I.Nonempty) :
    IsMinimaxApproximantOn F J I p₀ ↔
      p₀ ∈ J ∧ (∀ p ∈ J, BddAbove ((fun x ↦ |F p x|) '' I)) ∧
        sInf (supAbsError F I '' J) = supAbsError F I p₀ := by
  rw [IsMinimaxApproximantOn]
  constructor
  · rintro ⟨hp₀, hbdd, hmin⟩
    refine ⟨hp₀, hbdd, le_antisymm
      (csInf_le ⟨0, ?_⟩ ⟨p₀, hp₀, rfl⟩)
      (le_csInf ⟨supAbsError F I p₀, p₀, hp₀, rfl⟩ ?_)⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact supAbsError_nonneg hI (hbdd p hp)
    · rintro _ ⟨p, hp, rfl⟩
      exact hmin p hp
  · rintro ⟨hp₀, hbdd, hinf⟩
    refine ⟨hp₀, hbdd, fun p hp ↦ ?_⟩
    rw [← hinf]
    refine csInf_le ⟨0, ?_⟩ ⟨p, hp, rfl⟩
    rintro _ ⟨q, hq, rfl⟩
    exact supAbsError_nonneg hI (hbdd q hq)

/-! ### Open-Interval Monotone Form of L'Hôpital's Rule -/

private noncomputable def zeroExtendLeft (f : ℝ → ℝ) (a : ℝ) (x : ℝ) : ℝ :=
  if x ≤ a then 0 else f x

private lemma continuousOn_zeroExtendLeft {f : ℝ → ℝ} {a b' b : ℝ}
    (hb'b : b' < b) (hf_cont : ContinuousOn f (Ioo a b))
    (hf_tend : Tendsto f (𝓝[>] a) (𝓝 0)) :
    ContinuousOn (zeroExtendLeft f a) (Icc a b') := by
  intro x hx
  rcases hx.1.eq_or_lt with rfl | hax
  · have htend : ContinuousWithinAt (zeroExtendLeft f a) (Ioi a) a := by
      rw [ContinuousWithinAt, show zeroExtendLeft f a a = 0 by simp [zeroExtendLeft]]
      refine hf_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t (ht : a < t)
      simp [zeroExtendLeft, not_le.mpr ht]
    have hsub : Icc a b' ⊆ insert a (Ioi a) := fun t ht ↦ by
      rcases ht.1.eq_or_lt with rfl | hat
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ hat
    exact (continuousWithinAt_insert_self.mpr htend).mono hsub
  · have hmem : Ioi a ∈ 𝓝 x := Ioi_mem_nhds hax
    have heq : zeroExtendLeft f a =ᶠ[𝓝 x] f := by
      filter_upwards [hmem] with t (ht : a < t)
      simp [zeroExtendLeft, not_le.mpr ht]
    exact ((hf_cont.continuousAt (Ioo_mem_nhds hax (hx.2.trans_lt hb'b))).congr_of_eventuallyEq
      heq).continuousWithinAt

/-- **Monotone form of L'Hôpital's rule (left endpoint limit, strictly increasing)**: if `f` and `g`
are continuous and differentiable on `(a, b)`, satisfy `f(a+) = g(a+) = 0` and `deriv g x ≠ 0` on
`(a, b)`, and `x ↦ deriv f x / deriv g x` is strictly increasing on `(a, b)`, then `x ↦ f x / g x`
is strictly increasing on `(a, b)`. -/
theorem strictMonoOn_div_of_tendsto_left {f g : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Ioo a b)) (hg_cont : ContinuousOn g (Ioo a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Ioo a b)) :
    StrictMonoOn (fun x ↦ f x / g x) (Ioo a b) := by
  intro x hx y hy hxy
  obtain ⟨b', hyb', hb'b⟩ := exists_between hy.2
  have hsub_oo : Ioo a b' ⊆ Ioo a b := Ioo_subset_Ioo_right hb'b.le
  have hfc' : ContinuousOn (zeroExtendLeft f a) (Icc a b') :=
    continuousOn_zeroExtendLeft hb'b hf_cont hfa
  have hgc' : ContinuousOn (zeroExtendLeft g a) (Icc a b') :=
    continuousOn_zeroExtendLeft hb'b hg_cont hga
  have heq_f : ∀ t ∈ Ioo a b', zeroExtendLeft f a =ᶠ[𝓝 t] f := fun t ht ↦ by
    filter_upwards [Ioi_mem_nhds ht.1] with s (hs : a < s)
    simp [zeroExtendLeft, not_le.mpr hs]
  have heq_g : ∀ t ∈ Ioo a b', zeroExtendLeft g a =ᶠ[𝓝 t] g := fun t ht ↦ by
    filter_upwards [Ioi_mem_nhds ht.1] with s (hs : a < s)
    simp [zeroExtendLeft, not_le.mpr hs]
  have hfd' : DifferentiableOn ℝ (zeroExtendLeft f a) (Ioo a b') := fun t ht ↦
    ((hf_diff t (hsub_oo ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub_oo ht))).congr_of_eventuallyEq
      (heq_f t ht) |>.differentiableWithinAt
  have hgd' : DifferentiableOn ℝ (zeroExtendLeft g a) (Ioo a b') := fun t ht ↦
    ((hg_diff t (hsub_oo ht)).differentiableAt
      (isOpen_Ioo.mem_nhds (hsub_oo ht))).congr_of_eventuallyEq
      (heq_g t ht) |>.differentiableWithinAt
  have hg'_ext : ∀ t ∈ Ioo a b', deriv (zeroExtendLeft g a) t ≠ 0 := fun t ht ↦ by
    rw [(heq_g t ht).deriv_eq]
    exact hg' t (hsub_oo ht)
  have hmono' : StrictMonoOn
      (fun t ↦ deriv (zeroExtendLeft f a) t / deriv (zeroExtendLeft g a) t) (Ioo a b') := by
    intro u hu v hv huv
    dsimp only
    rw [(heq_f u hu).deriv_eq, (heq_g u hu).deriv_eq,
      (heq_f v hv).deriv_eq, (heq_g v hv).deriv_eq]
    exact hmono (hsub_oo hu) (hsub_oo hv) huv
  have hres := PaperLib.Real.strictMonoOn_div_of_deriv_div hfc' hgc' hfd' hgd' hg'_ext
    (by simp [zeroExtendLeft]) (by simp [zeroExtendLeft]) hmono'
    ⟨hx.1, hxy.trans hyb'⟩ ⟨hy.1, hyb'⟩ hxy
  simpa [zeroExtendLeft, not_le.mpr hx.1, not_le.mpr hy.1] using hres

/-- **Monotone form of L'Hôpital's rule (left endpoint limit, strictly decreasing)**. -/
theorem strictAntiOn_div_of_tendsto_left {f g : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Ioo a b)) (hg_cont : ContinuousOn g (Ioo a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0)) (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Ioo a b)) :
    StrictAntiOn (fun x ↦ f x / g x) (Ioo a b) := by
  have hm := strictMonoOn_div_of_tendsto_left (f := fun s ↦ -f s) (g := g)
    (fun x hx ↦ (hf_cont x hx).neg) hg_cont
    (fun x hx ↦ (hf_diff x hx).neg) hg_diff hg'
    (by simpa using hfa.neg) hga (fun x hx y hy hxy ↦ by
      dsimp only
      have hd : ∀ t, deriv (fun s ↦ -f s) t = -deriv f t := fun t ↦ deriv.fun_neg
      rw [hd x, hd y, neg_div, neg_div]
      exact neg_lt_neg (hanti hx hy hxy))
  intro x hx y hy hxy
  have hlt := hm hx hy hxy
  dsimp only at hlt
  rw [neg_div, neg_div, neg_lt_neg_iff] at hlt
  exact hlt

/-- **Monotone form of L'Hôpital's rule (right endpoint limit, strictly increasing)**. -/
theorem strictMonoOn_div_of_tendsto_right {f g : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Ioo a b)) (hg_cont : ContinuousOn g (Ioo a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hmono : StrictMonoOn (fun x ↦ deriv f x / deriv g x) (Ioo a b)) :
    StrictMonoOn (fun x ↦ f x / g x) (Ioo a b) := by
  have hmaps : MapsTo Neg.neg (Ioo (-b) (-a)) (Ioo a b) := fun t ht ↦
    ⟨lt_neg.mp ht.2, neg_lt.mp ht.1⟩
  have hderiv_neg : ∀ {h : ℝ → ℝ}, DifferentiableOn ℝ h (Ioo a b) →
      ∀ t ∈ Ioo (-b) (-a), HasDerivAt (fun s ↦ h (-s)) (-deriv h (-t)) t := by
    intro h hhd t ht
    have hdiff : DifferentiableAt ℝ h (-t) :=
      (hhd (-t) (hmaps ht)).differentiableAt (isOpen_Ioo.mem_nhds (hmaps ht))
    simpa only [Function.comp_def, mul_neg, mul_one] using
      hdiff.hasDerivAt.comp t (hasDerivAt_neg t)
  have hanti_neg : StrictAntiOn (fun s ↦ f (-s) / g (-s)) (Ioo (-b) (-a)) := by
    refine strictAntiOn_div_of_tendsto_left
      (hf_cont.comp continuous_neg.continuousOn hmaps)
      (hg_cont.comp continuous_neg.continuousOn hmaps)
      (fun t ht ↦ (hderiv_neg hf_diff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (hderiv_neg hg_diff t ht).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv_neg hg_diff t ht).deriv]
        exact neg_ne_zero.mpr (hg' (-t) (hmaps ht)))
      (by simpa only [Function.comp_def, neg_neg] using hfb.comp tendsto_neg_nhdsGT_neg)
      (by simpa only [Function.comp_def, neg_neg] using hgb.comp tendsto_neg_nhdsGT_neg)
      (fun u hu v hv huv ↦ by
        dsimp only
        rw [(hderiv_neg hf_diff u hu).deriv, (hderiv_neg hg_diff u hu).deriv,
          (hderiv_neg hf_diff v hv).deriv, (hderiv_neg hg_diff v hv).deriv,
          neg_div_neg_eq, neg_div_neg_eq]
        exact hmono (hmaps hv) (hmaps hu) (neg_lt_neg huv))
  intro x hx y hy hxy
  simpa only [neg_neg] using
    hanti_neg ⟨neg_lt_neg hy.2, neg_lt_neg hy.1⟩ ⟨neg_lt_neg hx.2, neg_lt_neg hx.1⟩
      (neg_lt_neg hxy)

/-- **Monotone form of L'Hôpital's rule (right endpoint limit, strictly decreasing)**. -/
theorem strictAntiOn_div_of_tendsto_right {f g : ℝ → ℝ} {a b : ℝ}
    (hf_cont : ContinuousOn f (Ioo a b)) (hg_cont : ContinuousOn g (Ioo a b))
    (hf_diff : DifferentiableOn ℝ f (Ioo a b)) (hg_diff : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hfb : Tendsto f (𝓝[<] b) (𝓝 0)) (hgb : Tendsto g (𝓝[<] b) (𝓝 0))
    (hanti : StrictAntiOn (fun x ↦ deriv f x / deriv g x) (Ioo a b)) :
    StrictAntiOn (fun x ↦ f x / g x) (Ioo a b) := by
  have hm := strictMonoOn_div_of_tendsto_right (f := fun s ↦ -f s) (g := g)
    (fun x hx ↦ (hf_cont x hx).neg) hg_cont
    (fun x hx ↦ (hf_diff x hx).neg) hg_diff hg'
    (by simpa using hfb.neg) hgb (fun x hx y hy hxy ↦ by
      dsimp only
      have hd : ∀ t, deriv (fun s ↦ -f s) t = -deriv f t := fun t ↦ deriv.fun_neg
      rw [hd x, hd y, neg_div, neg_div]
      exact neg_lt_neg (hanti hx hy hxy))
  intro x hx y hy hxy
  have hlt := hm hx hy hxy
  dsimp only at hlt
  rw [neg_div, neg_div, neg_lt_neg_iff] at hlt
  exact hlt

/-! ### Alternating Maclaurin Polynomial Bounds for `sin` and `cos` -/

/-- Maclaurin partial sum of `Real.sin` with `n` terms (degree `2 * n - 1`). -/
noncomputable def sinPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1)! : ℝ)

/-- Maclaurin partial sum of `Real.cos` with `n` terms (degree `2 * n - 2`). -/
noncomputable def cosPoly (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k)! : ℝ)

@[simp]
theorem sinPoly_zero (x : ℝ) : sinPoly 0 x = 0 := by simp [sinPoly]

theorem sinPoly_succ (n : ℕ) (x : ℝ) :
    sinPoly (n + 1) x =
      sinPoly n x + (-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) :=
  Finset.sum_range_succ _ n

@[simp]
theorem sinPoly_eval_zero (n : ℕ) : sinPoly n 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [sinPoly_succ, ih]

@[simp]
theorem cosPoly_zero (x : ℝ) : cosPoly 0 x = 0 := by simp [cosPoly]

theorem cosPoly_succ (n : ℕ) (x : ℝ) :
    cosPoly (n + 1) x = cosPoly n x + (-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n)! : ℝ) :=
  Finset.sum_range_succ _ n

@[simp]
theorem cosPoly_one (x : ℝ) : cosPoly 1 x = 1 := by simp [cosPoly]

theorem cosPoly_eval_zero {n : ℕ} (hn : 1 ≤ n) : cosPoly n 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 from rfl, cosPoly_succ, ih (by omega)]
    simp

theorem hasDerivAt_sinPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (sinPoly n) (cosPoly n x) x := by
  induction n with
  | zero =>
    have hfun : sinPoly 0 = fun _ : ℝ ↦ (0 : ℝ) := by
      ext t
      exact sinPoly_zero t
    rw [hfun, cosPoly_zero]
    exact hasDerivAt_const x (0 : ℝ)
  | succ n ih =>
    have hterm : HasDerivAt
        (fun t ↦ (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1)! : ℝ))
        ((-1 : ℝ) ^ n * x ^ (2 * n) / ((2 * n)! : ℝ)) x := by
      have hd := ((hasDerivAt_pow (2 * n + 1) x).const_mul ((-1 : ℝ) ^ n)).div_const
        ((2 * n + 1)! : ℝ)
      refine hd.congr_deriv ?_
      have hfac : ((2 * n + 1)! : ℝ) = (2 * (n : ℝ) + 1) * ((2 * n)! : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hnat : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by
        push_cast
        ring
      have hsub : 2 * n + 1 - 1 = 2 * n := Nat.add_sub_cancel _ 1
      have hne : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne' : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
      rw [hsub, hfac, hnat]
      field_simp [hne, hne']
    have hfun : sinPoly (n + 1) =
        sinPoly n + fun t ↦ (-1 : ℝ) ^ n * t ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) := by
      ext t
      exact sinPoly_succ n t
    rw [hfun, cosPoly_succ]
    exact ih.add hterm

theorem hasDerivAt_cosPoly (n : ℕ) (x : ℝ) :
    HasDerivAt (cosPoly (n + 1)) (-sinPoly n x) x := by
  induction n with
  | zero =>
    have hfun : cosPoly 1 = fun _ : ℝ ↦ (1 : ℝ) := by
      ext t
      exact cosPoly_one t
    rw [hfun, sinPoly_zero, neg_zero]
    exact hasDerivAt_const x (1 : ℝ)
  | succ n ih =>
    have hterm : HasDerivAt
        (fun t ↦ (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) / ((2 * (n + 1))! : ℝ))
        (-((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1)! : ℝ))) x := by
      have hd := ((hasDerivAt_pow (2 * (n + 1)) x).const_mul
        ((-1 : ℝ) ^ (n + 1))).div_const ((2 * (n + 1))! : ℝ)
      refine hd.congr_deriv ?_
      have hfac : ((2 * (n + 1))! : ℝ) = (2 * (n : ℝ) + 2) * ((2 * n + 1)! : ℝ) := by
        rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ]
        push_cast
        ring
      have hnat : ((2 * (n + 1) : ℕ) : ℝ) = 2 * (n : ℝ) + 2 := by
        push_cast
        ring
      have hsub : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      have hne : ((2 * n + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne' : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
      rw [hsub, pow_succ, hfac, hnat]
      field_simp [hne, hne']
    have hfun : cosPoly (n + 2) =
        cosPoly (n + 1) +
          fun t ↦ (-1 : ℝ) ^ (n + 1) * t ^ (2 * (n + 1)) / ((2 * (n + 1))! : ℝ) := by
      ext t
      exact cosPoly_succ (n + 1) t
    have hder : -sinPoly (n + 1) x =
        -sinPoly n x + -((-1 : ℝ) ^ n * x ^ (2 * n + 1) / ((2 * n + 1)! : ℝ)) := by
      rw [sinPoly_succ]
      ring
    rw [hfun, hder]
    exact ih.add hterm

private lemma trig_maclaurin_bounds (k : ℕ) :
    (∀ x : ℝ, 0 < x → Real.sin x < sinPoly (2 * k + 1) x) ∧
    (∀ x : ℝ, 0 < x → cosPoly (2 * k + 2) x < Real.cos x) ∧
    (∀ x : ℝ, 0 < x → sinPoly (2 * k + 2) x < Real.sin x) ∧
    (∀ x : ℝ, 0 < x → Real.cos x < cosPoly (2 * k + 3) x) := by
  have step_cos_lt_to_sin_lt : ∀ m : ℕ,
      (∀ x : ℝ, 0 < x → Real.cos x < cosPoly m x) →
      (∀ x : ℝ, 0 < x → Real.sin x < sinPoly m x) := by
    intro m hcos x hx
    let g := fun t ↦ sinPoly m t - Real.sin t
    have hmono : StrictMonoOn g (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (f := g) (convex_Ici 0)
        (fun t _ ↦ ((hasDerivAt_sinPoly m t).continuousAt.sub
          Real.continuous_sin.continuousAt).continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt g (cosPoly m t - Real.cos t) t :=
        (hasDerivAt_sinPoly m t).sub (Real.hasDerivAt_sin t)
      have hderiv : deriv g t = cosPoly m t - Real.cos t := hd.deriv
      rw [hderiv, sub_pos]
      exact hcos t ht
    have h0 := hmono self_mem_Ici hx.le hx
    simpa [g] using h0
  have step_sin_lt_to_cos_gt : ∀ m : ℕ,
      (∀ x : ℝ, 0 < x → Real.sin x < sinPoly m x) →
      (∀ x : ℝ, 0 < x → cosPoly (m + 1) x < Real.cos x) := by
    intro m hsin x hx
    let g := fun t ↦ Real.cos t - cosPoly (m + 1) t
    have hmono : StrictMonoOn g (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (f := g) (convex_Ici 0) (fun t _ ↦
        (Real.continuous_cos.continuousAt.sub
          (hasDerivAt_cosPoly m t).continuousAt).continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt g (-Real.sin t - -sinPoly m t) t :=
        (Real.hasDerivAt_cos t).sub (hasDerivAt_cosPoly m t)
      have hderiv : deriv g t = -Real.sin t - -sinPoly m t := hd.deriv
      rw [hderiv]
      linarith [hsin t ht]
    have h0 := hmono self_mem_Ici hx.le hx
    simpa [g, cosPoly_eval_zero (Nat.succ_pos m)] using h0
  have step_cos_gt_to_sin_gt : ∀ m : ℕ,
      (∀ x : ℝ, 0 < x → cosPoly m x < Real.cos x) →
      (∀ x : ℝ, 0 < x → sinPoly m x < Real.sin x) := by
    intro m hcos x hx
    let g := fun t ↦ Real.sin t - sinPoly m t
    have hmono : StrictMonoOn g (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (f := g) (convex_Ici 0) (fun t _ ↦
        (Real.continuous_sin.continuousAt.sub
          (hasDerivAt_sinPoly m t).continuousAt).continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt g (Real.cos t - cosPoly m t) t :=
        (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPoly m t)
      have hderiv : deriv g t = Real.cos t - cosPoly m t := hd.deriv
      rw [hderiv, sub_pos]
      exact hcos t ht
    have h0 := hmono self_mem_Ici hx.le hx
    simpa [g] using h0
  have step_sin_gt_to_cos_lt : ∀ m : ℕ,
      (∀ x : ℝ, 0 < x → sinPoly m x < Real.sin x) →
      (∀ x : ℝ, 0 < x → Real.cos x < cosPoly (m + 1) x) := by
    intro m hsin x hx
    let g := fun t ↦ cosPoly (m + 1) t - Real.cos t
    have hmono : StrictMonoOn g (Ici 0) := by
      refine strictMonoOn_of_deriv_pos (f := g) (convex_Ici 0) (fun t _ ↦
        ((hasDerivAt_cosPoly m t).continuousAt.sub
          Real.continuous_cos.continuousAt).continuousWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt g (-sinPoly m t - -Real.sin t) t :=
        (hasDerivAt_cosPoly m t).sub (Real.hasDerivAt_cos t)
      have hderiv : deriv g t = -sinPoly m t - -Real.sin t := hd.deriv
      rw [hderiv]
      linarith [hsin t ht]
    have h0 := hmono self_mem_Ici hx.le hx
    simpa [g, cosPoly_eval_zero (Nat.succ_pos m)] using h0
  induction k with
  | zero =>
    have hsin1 : ∀ x : ℝ, 0 < x → Real.sin x < sinPoly 1 x := fun x hx ↦ by
      simpa [sinPoly] using Real.sin_lt hx
    have hcos2 := step_sin_lt_to_cos_gt 1 hsin1
    have hsin2 := step_cos_gt_to_sin_gt 2 hcos2
    have hcos3 := step_sin_gt_to_cos_lt 2 hsin2
    exact ⟨hsin1, hcos2, hsin2, hcos3⟩
  | succ k ih =>
    rcases ih with ⟨_, _, _, hcos2k3⟩
    have hsin2k3 := step_cos_lt_to_sin_lt (2 * k + 3) hcos2k3
    have hcos2k4 := step_sin_lt_to_cos_gt (2 * k + 3) hsin2k3
    have hsin2k4 := step_cos_gt_to_sin_gt (2 * k + 4) hcos2k4
    have hcos2k5 := step_sin_gt_to_cos_lt (2 * k + 4) hsin2k4
    exact ⟨hsin2k3, hcos2k4, hsin2k4, hcos2k5⟩

/-- For any `k : ℕ` with `1 ≤ k` and `x > 0`, `Real.cos x < cosPoly (2 * k + 1) x`. -/
theorem cos_lt_cosPoly_odd {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 0 < x) :
    Real.cos x < cosPoly (2 * k + 1) x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa [Nat.mul_add] using (trig_maclaurin_bounds m).2.2.2 x hx

/-- For any `k : ℕ` and `x > 0`, `Real.sin x < sinPoly (2 * k + 1) x`. -/
theorem sin_lt_sinPoly_odd (k : ℕ) {x : ℝ} (hx : 0 < x) :
    Real.sin x < sinPoly (2 * k + 1) x :=
  (trig_maclaurin_bounds k).1 x hx

/-- For any `k : ℕ` and `x > 0`, `cosPoly (2 * k + 2) x < Real.cos x`. -/
theorem cosPoly_even_lt_cos (k : ℕ) {x : ℝ} (hx : 0 < x) :
    cosPoly (2 * k + 2) x < Real.cos x :=
  (trig_maclaurin_bounds k).2.1 x hx

/-- For any `k : ℕ` and `x > 0`, `sinPoly (2 * k + 2) x < Real.sin x`. -/
theorem sinPoly_even_lt_sin (k : ℕ) {x : ℝ} (hx : 0 < x) :
    sinPoly (2 * k + 2) x < Real.sin x :=
  (trig_maclaurin_bounds k).2.2.1 x hx

/-- Degree-4 Maclaurin upper bound for `cos x` on `(0, ∞)`. -/
theorem cos_lt_maclaurin4 {x : ℝ} (hx : 0 < x) :
    Real.cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := cos_lt_cosPoly_odd le_rfl hx
  simp only [cosPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  linarith

/-- Degree-6 Maclaurin lower bound for `cos x` on `(0, ∞)`. -/
theorem maclaurin6_lt_cos {x : ℝ} (hx : 0 < x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 < Real.cos x := by
  have h := cosPoly_even_lt_cos 1 hx
  simp only [cosPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  linarith

/-- Degree-5 Maclaurin upper bound for `sin x` on `(0, ∞)`. -/
theorem sin_lt_maclaurin5 {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := sin_lt_sinPoly_odd 1 hx
  simp only [sinPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  linarith

/-- Degree-7 Maclaurin lower bound for `sin x` on `(0, ∞)`. -/
theorem maclaurin7_lt_sin {x : ℝ} (hx : 0 < x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 < Real.sin x := by
  have h := sinPoly_even_lt_sin 1 hx
  simp only [sinPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  linarith

/-- Degree-9 Maclaurin upper bound for `sin x` on `(0, ∞)`. -/
theorem sin_lt_maclaurin9 {x : ℝ} (hx : 0 < x) :
    Real.sin x < x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := sin_lt_sinPoly_odd 2 hx
  simp only [sinPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  norm_num at h
  linarith

/-! ### Sinc Derivative Numerators and Exact Iterated Derivatives -/

/-- Numerator `x cos x - sin x` of `(sinc x)' = sincNumer₁ x / x^2`. -/
noncomputable def sincNumer₁ (x : ℝ) : ℝ := x * Real.cos x - Real.sin x

/-- Numerator `-2x cos x - (x^2 - 2) sin x` of `(sinc x)'' = sincNumer₂ x / x^3`. -/
noncomputable def sincNumer₂ (x : ℝ) : ℝ :=
  -2 * x * Real.cos x - (x ^ 2 - 2) * Real.sin x

/-- Numerator `(-x^3 + 6x) cos x + (3x^2 - 6) sin x` of `(sinc x)''' = sincNumer₃ x / x^4`. -/
noncomputable def sincNumer₃ (x : ℝ) : ℝ :=
  (-x ^ 3 + 6 * x) * Real.cos x + (3 * x ^ 2 - 6) * Real.sin x

/-- Numerator `4x(x^2 - 6) cos x + (x^4 - 12x^2 + 24) sin x` of `(sinc x)''''`. -/
noncomputable def sincNumer₄ (x : ℝ) : ℝ :=
  4 * x * (x ^ 2 - 6) * Real.cos x + (x ^ 4 - 12 * x ^ 2 + 24) * Real.sin x

@[simp] theorem sincNumer₁_zero : sincNumer₁ 0 = 0 := by simp [sincNumer₁]
@[simp] theorem sincNumer₂_zero : sincNumer₂ 0 = 0 := by simp [sincNumer₂]
@[simp] theorem sincNumer₃_zero : sincNumer₃ 0 = 0 := by simp [sincNumer₃]
@[simp] theorem sincNumer₄_zero : sincNumer₄ 0 = 0 := by simp [sincNumer₄]

theorem hasDerivAt_sincNumer₁ (x : ℝ) :
    HasDerivAt sincNumer₁ (-x * Real.sin x) x := by
  unfold sincNumer₁
  convert ((hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)).sub (Real.hasDerivAt_sin x) using 1
  ring

theorem hasDerivAt_sincNumer₂ (x : ℝ) :
    HasDerivAt sincNumer₂ (-x ^ 2 * Real.cos x) x := by
  unfold sincNumer₂
  have h1 : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) x := by
    simpa using (hasDerivAt_id' x).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const (2 : ℝ)
  convert (h1.mul (Real.hasDerivAt_cos x)).sub (h2.mul (Real.hasDerivAt_sin x)) using 1
  ring

theorem hasDerivAt_sincNumer₃ (x : ℝ) :
    HasDerivAt sincNumer₃ (x ^ 3 * Real.sin x) x := by
  unfold sincNumer₃
  have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 3 + 6 * t) (-3 * x ^ 2 + 6) x := by
    convert (hasDerivAt_pow 3 x).neg.add ((hasDerivAt_id' x).const_mul (6 : ℝ)) using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2 - 6) (6 * x) x := by
    convert ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).sub_const (6 : ℝ) using 1
    ring
  convert (h1.mul (Real.hasDerivAt_cos x)).add (h2.mul (Real.hasDerivAt_sin x)) using 1
  ring

theorem hasDerivAt_sincNumer₄ (x : ℝ) :
    HasDerivAt sincNumer₄ (x ^ 4 * Real.cos x) x := by
  unfold sincNumer₄
  have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t * (t ^ 2 - 6)) (12 * x ^ 2 - 24) x := by
    have ha : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
      simpa using (hasDerivAt_id' x).const_mul (4 : ℝ)
    have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 6) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (6 : ℝ)
    convert ha.mul hb using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 4 - 12 * t ^ 2 + 24) (4 * x ^ 3 - 24 * x) x := by
    convert ((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 2 x).const_mul (12 : ℝ))).add_const
      (24 : ℝ) using 1
    ring
  convert (h1.mul (Real.hasDerivAt_cos x)).add (h2.mul (Real.hasDerivAt_sin x)) using 1
  ring

theorem sincNumer₁_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    sincNumer₁ x < 0 := by
  have hanti : StrictAntiOn sincNumer₁ (Icc 0 (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hasDerivAt_sincNumer₁ t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_sincNumer₁ t).deriv]
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_mem_Ioo ⟨ht.1, ht.2.trans (half_lt_self Real.pi_pos)⟩
    nlinarith [ht.1]
  simpa using hanti (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx.1.le, hx.2.le⟩ hx.1

theorem sincNumer₂_neg_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    sincNumer₂ x < 0 := by
  have hanti : StrictAntiOn sincNumer₂ (Icc 0 (Real.pi / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hasDerivAt_sincNumer₂ t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_sincNumer₂ t).deriv]
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans ht.1, ht.2⟩
    nlinarith [sq_pos_of_pos ht.1]
  simpa using hanti (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx.1.le, hx.2.le⟩ hx.1

theorem sincNumer₃_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < sincNumer₃ x := by
  have hmono : StrictMonoOn sincNumer₃ (Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hasDerivAt_sincNumer₃ t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_sincNumer₃ t).deriv]
    have hsin : 0 < Real.sin t :=
      Real.sin_pos_of_mem_Ioo ⟨ht.1, ht.2.trans (half_lt_self Real.pi_pos)⟩
    exact mul_pos (pow_pos ht.1 3) hsin
  simpa using hmono (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx.1.le, hx.2.le⟩ hx.1

theorem sincNumer₄_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 (Real.pi / 2)) :
    0 < sincNumer₄ x := by
  have hmono : StrictMonoOn sincNumer₄ (Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hasDerivAt_sincNumer₄ t).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hasDerivAt_sincNumer₄ t).deriv]
    have hcos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans ht.1, ht.2⟩
    exact mul_pos (pow_pos ht.1 4) hcos
  simpa using hmono (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx.1.le, hx.2.le⟩ hx.1

/-- Small-`x` upper bound `sincNumer₃ x ≤ x ^ 5 / 5` on `[0, π / 2]`. -/
theorem sincNumer₃_le_pow_five {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    sincNumer₃ x ≤ x ^ 5 / 5 := by
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ 5 / 5 - sincNumer₃ t) (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (f := fun t : ℝ ↦ t ^ 5 / 5 - sincNumer₃ t)
      (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (((continuous_pow 5).div_const 5).continuousAt.sub
        (hasDerivAt_sincNumer₃ t).continuousAt).continuousWithinAt)
      (fun t _ ↦ (((hasDerivAt_pow 5 t).div_const 5).sub
        (hasDerivAt_sincNumer₃ t)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5 - sincNumer₃ s)
        (t ^ 4 - t ^ 3 * Real.sin t) t := by
      convert ((hasDerivAt_pow 5 t).div_const 5).sub (hasDerivAt_sincNumer₃ t) using 1
      ring
    rw [hd.deriv]
    have hsin : Real.sin t ≤ t := Real.sin_le ht.1.le
    calc 0 ≤ t ^ 3 * (t - Real.sin t) := mul_nonneg (pow_nonneg ht.1.le 3) (sub_nonneg.mpr hsin)
      _ = t ^ 4 - t ^ 3 * Real.sin t := by ring
  have h0 := hmono (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx0, hxpi⟩ hx0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sincNumer₃_zero,
    sub_zero] at h0
  linarith

/-- Small-`x` two-sided bound on `sincNumer₂ x` for `x ∈ [0, π / 2]`:
`-x^3 / 3 ≤ sincNumer₂ x ≤ -x^3 / 3 + x^5 / 10`. -/
theorem sincNumer₂_bounds {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    -x ^ 3 / 3 ≤ sincNumer₂ x ∧ sincNumer₂ x ≤ -x ^ 3 / 3 + x ^ 5 / 10 := by
  constructor
  · have hmono : MonotoneOn (fun t : ℝ ↦ sincNumer₂ t + t ^ 3 / 3) (Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (f := fun t : ℝ ↦ sincNumer₂ t + t ^ 3 / 3)
        (convex_Icc 0 (Real.pi / 2))
        (fun t _ ↦ ((hasDerivAt_sincNumer₂ t).continuousAt.add
          ((continuous_pow 3).div_const 3).continuousAt).continuousWithinAt)
        (fun t _ ↦ ((hasDerivAt_sincNumer₂ t).add
          ((hasDerivAt_pow 3 t).div_const 3)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ sincNumer₂ s + s ^ 3 / 3)
          (t ^ 2 * (1 - Real.cos t)) t := by
        convert (hasDerivAt_sincNumer₂ t).add ((hasDerivAt_pow 3 t).div_const 3) using 1
        ring
      rw [hd.deriv]
      exact mul_nonneg (sq_nonneg t) (sub_nonneg.mpr (Real.cos_le_one t))
    have h0 := hmono (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx0, hxpi⟩ hx0
    simp only [sincNumer₂_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero] at h0
    linarith
  · have hmono : MonotoneOn (fun t : ℝ ↦ (-t ^ 3 / 3 + t ^ 5 / 10) - sincNumer₂ t)
        (Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg
        (f := fun t : ℝ ↦ (-t ^ 3 / 3 + t ^ 5 / 10) - sincNumer₂ t)
        (convex_Icc 0 (Real.pi / 2))
        (fun t _ ↦ ((((continuous_pow 3).neg.div_const 3).add
          ((continuous_pow 5).div_const 10)).continuousAt.sub
          (hasDerivAt_sincNumer₂ t).continuousAt).continuousWithinAt)
        (fun t _ ↦ ((((hasDerivAt_pow 3 t).neg.div_const 3).add
          ((hasDerivAt_pow 5 t).div_const 10)).sub
          (hasDerivAt_sincNumer₂ t)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ (-s ^ 3 / 3 + s ^ 5 / 10) - sincNumer₂ s)
          (t ^ 2 * (Real.cos t - (1 - t ^ 2 / 2))) t := by
        convert (((hasDerivAt_pow 3 t).neg.div_const 3).add
          ((hasDerivAt_pow 5 t).div_const 10)).sub (hasDerivAt_sincNumer₂ t) using 1
        ring
      rw [hd.deriv]
      exact mul_nonneg (sq_nonneg t) (sub_nonneg.mpr Real.one_sub_sq_div_two_le_cos)
    have h0 := hmono (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx0, hxpi⟩ hx0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      add_zero, sincNumer₂_zero, sub_zero] at h0
    linarith

/-- Small-`x` two-sided bound on `sincNumer₁ x` for `x ∈ [0, π / 2]`:
`-x^3 / 3 ≤ sincNumer₁ x ≤ 0`. -/
theorem sincNumer₁_bounds {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi / 2) :
    -x ^ 3 / 3 ≤ sincNumer₁ x ∧ sincNumer₁ x ≤ 0 := by
  constructor
  · have hmono : MonotoneOn (fun t : ℝ ↦ sincNumer₁ t + t ^ 3 / 3) (Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (f := fun t : ℝ ↦ sincNumer₁ t + t ^ 3 / 3)
        (convex_Icc 0 (Real.pi / 2))
        (fun t _ ↦ ((hasDerivAt_sincNumer₁ t).continuousAt.add
          ((continuous_pow 3).div_const 3).continuousAt).continuousWithinAt)
        (fun t _ ↦ ((hasDerivAt_sincNumer₁ t).add
          ((hasDerivAt_pow 3 t).div_const 3)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      have hd : HasDerivAt (fun s : ℝ ↦ sincNumer₁ s + s ^ 3 / 3)
          (t * (t - Real.sin t)) t := by
        convert (hasDerivAt_sincNumer₁ t).add ((hasDerivAt_pow 3 t).div_const 3) using 1
        ring
      rw [hd.deriv]
      exact mul_nonneg ht.1.le (sub_nonneg.mpr (Real.sin_le ht.1.le))
    have h0 := hmono (left_mem_Icc.mpr Real.pi_div_two_pos.le) ⟨hx0, hxpi⟩ hx0
    simp only [sincNumer₁_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      add_zero] at h0
    linarith
  · rcases hx0.eq_or_lt with rfl | hxpos
    · simp
    rcases hxpi.eq_or_lt with rfl | hxlt
    · simp [sincNumer₁]
    exact (sincNumer₁_neg_of_mem_Ioo ⟨hxpos, hxlt⟩).le

/-- General quotient-derivative recurrence: if `f x = (g x) / x ^ k` for `x ≠ 0` and
`HasDerivAt g g' x`, then `HasDerivAt f ((x * g' - k * g x) / x ^ (k + 1)) x`. -/
theorem hasDerivAt_div_pow {g : ℝ → ℝ} {g' x : ℝ} (k : ℕ) (hx : x ≠ 0)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ g t / t ^ k) ((x * g' - (k : ℝ) * g x) / x ^ (k + 1)) x := by
  have hp : HasDerivAt (fun t : ℝ ↦ t ^ k) ((k : ℝ) * x ^ (k - 1)) x := hasDerivAt_pow k x
  have hne : x ^ k ≠ 0 := pow_ne_zero k hx
  convert hg.div hp hne using 1
  rcases k with _ | k
  · simp [hx]
  · have hpow : x ^ (k + 1 + 1) = x * x ^ (k + 1) := by ring
    have hsq : (x ^ (k + 1)) ^ 2 = x ^ (k + 1) * x ^ (k + 1) := by ring
    rw [hpow, hsq]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    field_simp [hx, hne]
    ring

/-- Iterated derivatives of `Real.sinc` away from `0` (`x ≠ 0`). -/
theorem deriv_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    deriv Real.sinc x = sincNumer₁ x / x ^ 2 := by
  rw [(Real.hasDerivAt_sinc_of_ne_zero hx).deriv]
  rfl

theorem hasDerivAt_deriv_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (deriv Real.sinc) (sincNumer₂ x / x ^ 3) x := by
  have heq : deriv Real.sinc =ᶠ[𝓝 x] fun t ↦ sincNumer₁ t / t ^ 2 := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact deriv_sinc_of_ne_zero ht
  have hd := hasDerivAt_div_pow 2 hx (hasDerivAt_sincNumer₁ x)
  refine hd.congr_of_eventuallyEq heq |>.congr_deriv ?_
  unfold sincNumer₁ sincNumer₂
  ring

theorem iteratedDeriv_two_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 2 Real.sinc x = sincNumer₂ x / x ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_sinc_of_ne_zero hx).deriv]

theorem hasDerivAt_iteratedDeriv_two_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (iteratedDeriv 2 Real.sinc) (sincNumer₃ x / x ^ 4) x := by
  have heq : iteratedDeriv 2 Real.sinc =ᶠ[𝓝 x] fun t ↦ sincNumer₂ t / t ^ 3 := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact iteratedDeriv_two_sinc_of_ne_zero ht
  have hd := hasDerivAt_div_pow 3 hx (hasDerivAt_sincNumer₂ x)
  refine hd.congr_of_eventuallyEq heq |>.congr_deriv ?_
  unfold sincNumer₂ sincNumer₃
  ring

theorem iteratedDeriv_three_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 3 Real.sinc x = sincNumer₃ x / x ^ 4 := by
  rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_two_sinc_of_ne_zero hx).deriv]

theorem hasDerivAt_iteratedDeriv_three_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (iteratedDeriv 3 Real.sinc) (sincNumer₄ x / x ^ 5) x := by
  have heq : iteratedDeriv 3 Real.sinc =ᶠ[𝓝 x] fun t ↦ sincNumer₃ t / t ^ 4 := by
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact iteratedDeriv_three_sinc_of_ne_zero ht
  have hd := hasDerivAt_div_pow 4 hx (hasDerivAt_sincNumer₃ x)
  refine hd.congr_of_eventuallyEq heq |>.congr_deriv ?_
  unfold sincNumer₃ sincNumer₄
  ring

theorem iteratedDeriv_four_sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv 4 Real.sinc x = sincNumer₄ x / x ^ 5 := by
  rw [iteratedDeriv_succ, (hasDerivAt_iteratedDeriv_three_sinc_of_ne_zero hx).deriv]

/-! ### Jordan-Type Function Families and Stratification (Lemmas 2 & 3) -/

/-- Two-parameter Jordan-type difference family
`φ_{p, q}(x) = sinc x - 2 / π - p * (π ^ q - (2 * x) ^ q)`. -/
noncomputable def jordanPhi (p q x : ℝ) : ℝ :=
  Real.sinc x - 2 / Real.pi - p * (Real.pi ^ q - (2 * x) ^ q)

/-- Definitional unfolding of `jordanPhi`. -/
theorem jordanPhi_def (p q : ℝ) :
    jordanPhi p q = fun x ↦ Real.sinc x - 2 / Real.pi - p * (Real.pi ^ q - (2 * x) ^ q) := by
  ext x
  rw [jordanPhi]

/-- Evaluation formula for `jordanPhi`. -/
@[simp]
theorem jordanPhi_apply (p q x : ℝ) :
    jordanPhi p q x = Real.sinc x - 2 / Real.pi - p * (Real.pi ^ q - (2 * x) ^ q) := by
  rw [jordanPhi]

/-- Upper-branch coefficient `A(q) = (π - 2) / π ^ (q + 1)`. -/
noncomputable def coeffA (q : ℝ) : ℝ :=
  (Real.pi - 2) / Real.pi ^ (q + 1)

/-- Definitional unfolding of `coeffA`. -/
theorem coeffA_def : coeffA = fun q ↦ (Real.pi - 2) / Real.pi ^ (q + 1) := by
  ext q
  rw [coeffA]

/-- Evaluation formula for `coeffA`. -/
@[simp]
theorem coeffA_apply (q : ℝ) : coeffA q = (Real.pi - 2) / Real.pi ^ (q + 1) := by
  rw [coeffA]

/-- Lower-branch coefficient `B(q) = 2 / (q * π ^ (q + 1))`. -/
noncomputable def coeffB (q : ℝ) : ℝ :=
  2 / (q * Real.pi ^ (q + 1))

/-- Definitional unfolding of `coeffB`. -/
theorem coeffB_def : coeffB = fun q ↦ 2 / (q * Real.pi ^ (q + 1)) := by
  ext q
  rw [coeffB]

/-- Evaluation formula for `coeffB`. -/
@[simp]
theorem coeffB_apply (q : ℝ) : coeffB q = 2 / (q * Real.pi ^ (q + 1)) := by
  rw [coeffB]

/-- One-parameter family `φ_{A(q), q}(x)`. -/
noncomputable def jordanPhiA (q x : ℝ) : ℝ :=
  jordanPhi (coeffA q) q x

/-- Definitional unfolding of `jordanPhiA`. -/
theorem jordanPhiA_def (q : ℝ) : jordanPhiA q = jordanPhi (coeffA q) q := by
  ext x
  rw [jordanPhiA]

/-- Evaluation formula for `jordanPhiA`. -/
@[simp]
theorem jordanPhiA_apply (q x : ℝ) :
    jordanPhiA q x = Real.sinc x - 2 / Real.pi - coeffA q * (Real.pi ^ q - (2 * x) ^ q) := by
  rw [jordanPhiA, jordanPhi_apply]

/-- One-parameter family `φ_{B(q), q}(x)`. -/
noncomputable def jordanPhiB (q x : ℝ) : ℝ :=
  jordanPhi (coeffB q) q x

/-- Definitional unfolding of `jordanPhiB`. -/
theorem jordanPhiB_def (q : ℝ) : jordanPhiB q = jordanPhi (coeffB q) q := by
  ext x
  rw [jordanPhiB]

/-- Evaluation formula for `jordanPhiB`. -/
@[simp]
theorem jordanPhiB_apply (q x : ℝ) :
    jordanPhiB q x = Real.sinc x - 2 / Real.pi - coeffB q * (Real.pi ^ q - (2 * x) ^ q) := by
  rw [jordanPhiB, jordanPhi_apply]

/-- Algebraic simplification (7) for `φ_{A(q), q}(x)` on `x ≥ 0`:
`φ_{A(q), q}(x) = sinc x - 1 + (2x / π) ^ q * (1 - 2 / π)`. -/
theorem jordanPhiA_eq {q x : ℝ} (hx : 0 ≤ x) :
    jordanPhiA q x = Real.sinc x - 1 + (2 * x / Real.pi) ^ q * (1 - 2 / Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : Real.pi ≠ 0 := hpi.ne'
  have hpow1 : Real.pi ^ (q + 1) = Real.pi ^ q * Real.pi :=
    Real.rpow_add hpi q 1 |>.trans (by rw [Real.rpow_one])
  have hpow2 : (2 * x / Real.pi) ^ q = (2 * x) ^ q / Real.pi ^ q :=
    Real.div_rpow (by positivity) hpi.le q
  have hpiq : Real.pi ^ q ≠ 0 := (Real.rpow_pos_of_pos hpi q).ne'
  rw [jordanPhiA_apply, coeffA_apply, hpow1, hpow2]
  field_simp [hne, hpiq]
  ring

/-- Algebraic simplification (8) for `φ_{B(q), q}(x)` on `x ≥ 0`, `q ≠ 0`:
`φ_{B(q), q}(x) = sinc x - 2 / π - 2 / (q * π) + 2 ^ (q + 1) * x ^ q / (q * π ^ (q + 1))`. -/
theorem jordanPhiB_eq {q x : ℝ} (hq : q ≠ 0) (hx : 0 ≤ x) :
    jordanPhiB q x =
      Real.sinc x - 2 / Real.pi - 2 / (q * Real.pi) +
        2 ^ (q + 1) * x ^ q / (q * Real.pi ^ (q + 1)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : Real.pi ≠ 0 := hpi.ne'
  have hpow1 : Real.pi ^ (q + 1) = Real.pi ^ q * Real.pi :=
    Real.rpow_add hpi q 1 |>.trans (by rw [Real.rpow_one])
  have hpow2 : (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 :=
    Real.rpow_add two_pos q 1 |>.trans (by rw [Real.rpow_one])
  have hpow3 : (2 * x) ^ q = 2 ^ q * x ^ q :=
    Real.mul_rpow (z := q) zero_le_two hx
  have hpiq : Real.pi ^ q ≠ 0 := (Real.rpow_pos_of_pos hpi q).ne'
  rw [jordanPhiB_apply, coeffB_apply, hpow1, hpow2, hpow3]
  field_simp [hq, hne, hpiq]
  ring

theorem jordanPhi_pi_div_two (p q : ℝ) : jordanPhi p q (Real.pi / 2) = 0 := by
  have h2pi : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [jordanPhi_apply, Real.sinc_pi_div_two, h2pi]
  ring

theorem jordanPhiA_pi_div_two (q : ℝ) : jordanPhiA q (Real.pi / 2) = 0 := by
  rw [jordanPhiA_def, jordanPhi_pi_div_two]

theorem jordanPhiB_pi_div_two (q : ℝ) : jordanPhiB q (Real.pi / 2) = 0 := by
  rw [jordanPhiB_def, jordanPhi_pi_div_two]

theorem jordanPhi_zero {p q : ℝ} (hq : 0 < q) :
    jordanPhi p q 0 = 1 - 2 / Real.pi - p * Real.pi ^ q := by
  rw [jordanPhi_apply, Real.sinc_zero, mul_zero, Real.zero_rpow hq.ne', sub_zero]

theorem jordanPhiA_zero {q : ℝ} (hq : 0 < q) : jordanPhiA q 0 = 0 := by
  rw [jordanPhiA_eq le_rfl, mul_zero, zero_div, Real.zero_rpow hq.ne', zero_mul, add_zero,
    Real.sinc_zero, sub_self]

theorem jordanPhiB_zero {q : ℝ} (hq : 0 < q) :
    jordanPhiB q 0 = 1 - 2 / Real.pi - 2 / (q * Real.pi) := by
  rw [jordanPhiB_eq hq.ne' le_rfl, Real.zero_rpow hq.ne', mul_zero, zero_div, add_zero,
    Real.sinc_zero]

/-- Continuity of `x ↦ jordanPhi p q x` on `[0, ∞)` when `0 < q`. -/
theorem continuousOn_jordanPhi {p q : ℝ} (hq : 0 < q) :
    ContinuousOn (jordanPhi p q) (Ici 0) := by
  rw [jordanPhi_def]
  have h1 : ContinuousOn (fun x : ℝ ↦ Real.sinc x - 2 / Real.pi) (Ici 0) :=
    (Real.continuous_sinc.sub continuous_const).continuousOn
  have h2 : ContinuousOn (fun x : ℝ ↦ p * (Real.pi ^ q - (2 * x) ^ q)) (Ici 0) := by
    refine ContinuousOn.const_mul (continuousOn_const.sub ?_) p
    exact (continuous_const_mul (2 : ℝ)).continuousOn.rpow_const fun _ _ ↦ Or.inr hq.le
  exact h1.sub h2

theorem continuousOn_jordanPhiA {q : ℝ} (hq : 0 < q) :
    ContinuousOn (jordanPhiA q) (Ici 0) := by
  rw [jordanPhiA_def]
  exact continuousOn_jordanPhi hq

theorem continuousOn_jordanPhiB {q : ℝ} (hq : 0 < q) :
    ContinuousOn (jordanPhiB q) (Ici 0) := by
  rw [jordanPhiB_def]
  exact continuousOn_jordanPhi hq

/-- Derivative of `x ↦ jordanPhi p q x` on `(0, ∞)`. -/
theorem hasDerivAt_jordanPhi_x {p q x : ℝ} (hx : 0 < x) :
    HasDerivAt (jordanPhi p q)
      (sincNumer₁ x / x ^ 2 + p * q * 2 ^ q * x ^ (q - 1)) x := by
  rw [jordanPhi_def]
  have hsinc : HasDerivAt (fun t ↦ Real.sinc t - 2 / Real.pi) (sincNumer₁ x / x ^ 2) x := by
    simpa [sincNumer₁] using (Real.hasDerivAt_sinc_of_ne_zero hx.ne').sub_const (2 / Real.pi)
  have h2x : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hrpow : HasDerivAt (fun t : ℝ ↦ (2 * t) ^ q) (q * (2 * x) ^ (q - 1) * 2) x := by
    convert h2x.rpow_const (p := q) (Or.inl (mul_pos two_pos hx).ne') using 1
    ring
  have hterm : HasDerivAt (fun t : ℝ ↦ p * (Real.pi ^ q - (2 * t) ^ q))
      (-p * (q * (2 * x) ^ (q - 1) * 2)) x := by
    convert (hrpow.const_sub (Real.pi ^ q)).const_mul p using 1
    ring
  refine ((hsinc.sub hterm).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ rfl)).congr_deriv ?_
  have hmul : (2 * x) ^ (q - 1) = 2 ^ (q - 1) * x ^ (q - 1) :=
    Real.mul_rpow (z := q - 1) zero_le_two hx.le
  have htwo : (2 : ℝ) ^ (q - 1) * 2 = 2 ^ q := by
    calc (2 : ℝ) ^ (q - 1) * 2 = 2 ^ (q - 1) * 2 ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = 2 ^ ((q - 1) + 1) := (Real.rpow_add two_pos (q - 1) 1).symm
      _ = 2 ^ q := by ring_nf
  rw [hmul]
  calc sincNumer₁ x / x ^ 2 - -p * (q * (2 ^ (q - 1) * x ^ (q - 1)) * 2)
      = sincNumer₁ x / x ^ 2 + p * q * (2 ^ (q - 1) * 2) * x ^ (q - 1) := by ring
    _ = sincNumer₁ x / x ^ 2 + p * q * 2 ^ q * x ^ (q - 1) := by rw [htwo]

/-- Simplified derivative formula for `x ↦ jordanPhiA q x` on `(0, ∞)`:
`(φ_{A(q), q})'(x) = (sincNumer₁ x + q * (π - 2) / 2 * (2x / π) ^ (q + 1)) / x ^ 2`. -/
theorem hasDerivAt_jordanPhiA_x {q x : ℝ} (hx : 0 < x) :
    HasDerivAt (jordanPhiA q)
      ((sincNumer₁ x + q * (Real.pi - 2) / 2 * (2 * x / Real.pi) ^ (q + 1)) / x ^ 2) x := by
  rw [jordanPhiA_def]
  refine (hasDerivAt_jordanPhi_x (p := coeffA q) (q := q) hx).congr_deriv ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : Real.pi ≠ 0 := hpi.ne'
  have hxne : x ≠ 0 := hx.ne'
  have hpiq : Real.pi ^ (q + 1) ≠ 0 := (Real.rpow_pos_of_pos hpi (q + 1)).ne'
  have hdiv : (2 * x / Real.pi) ^ (q + 1) = (2 * x) ^ (q + 1) / Real.pi ^ (q + 1) :=
    Real.div_rpow (by positivity) hpi.le (q + 1)
  have hmul : (2 * x) ^ (q + 1) = 2 ^ (q + 1) * x ^ (q + 1) :=
    Real.mul_rpow (z := q + 1) zero_le_two hx.le
  have h2 : (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 :=
    Real.rpow_add two_pos q 1 |>.trans (by rw [Real.rpow_one])
  have hxq : x ^ (q + 1) = x ^ (q - 1) * x ^ 2 := by
    calc x ^ (q + 1) = x ^ ((q - 1) + 2) := by ring_nf
      _ = x ^ (q - 1) * x ^ (2 : ℝ) := Real.rpow_add hx (q - 1) 2
      _ = x ^ (q - 1) * x ^ 2 := by norm_num
  rw [hdiv, hmul, h2, hxq, coeffA_apply]
  field_simp [hxne, hpiq]

/-- Simplified derivative formula for `x ↦ jordanPhiB q x` on `(0, ∞)` when `q ≠ 0`:
`(φ_{B(q), q})'(x) = (sincNumer₁ x + (2x / π) ^ (q + 1)) / x ^ 2`. -/
theorem hasDerivAt_jordanPhiB_x {q x : ℝ} (hq : q ≠ 0) (hx : 0 < x) :
    HasDerivAt (jordanPhiB q)
      ((sincNumer₁ x + (2 * x / Real.pi) ^ (q + 1)) / x ^ 2) x := by
  rw [jordanPhiB_def]
  refine (hasDerivAt_jordanPhi_x (p := coeffB q) (q := q) hx).congr_deriv ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hxne : x ≠ 0 := hx.ne'
  have hpiq : Real.pi ^ (q + 1) ≠ 0 := (Real.rpow_pos_of_pos hpi (q + 1)).ne'
  have hdiv : (2 * x / Real.pi) ^ (q + 1) = (2 * x) ^ (q + 1) / Real.pi ^ (q + 1) :=
    Real.div_rpow (by positivity) hpi.le (q + 1)
  have hmul : (2 * x) ^ (q + 1) = 2 ^ (q + 1) * x ^ (q + 1) :=
    Real.mul_rpow (z := q + 1) zero_le_two hx.le
  have h2 : (2 : ℝ) ^ (q + 1) = 2 ^ q * 2 :=
    Real.rpow_add two_pos q 1 |>.trans (by rw [Real.rpow_one])
  have hxq : x ^ (q + 1) = x ^ (q - 1) * x ^ 2 := by
    calc x ^ (q + 1) = x ^ ((q - 1) + 2) := by ring_nf
      _ = x ^ (q - 1) * x ^ (2 : ℝ) := Real.rpow_add hx (q - 1) 2
      _ = x ^ (q - 1) * x ^ 2 := by norm_num
  rw [hdiv, hmul, h2, hxq, coeffB_apply]
  field_simp [hq, hxne, hpiq]

/-- For every fixed `q > 0`, `jordanPhi p q x` is decreasingly stratified with respect to
`p ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem jordanPhi_decreasinglyStratified_param {q : ℝ} (hq : 0 < q) :
    DecreasinglyStratifiedOn (fun p x ↦ jordanPhi p q x) (Ioi 0) (Ioo 0 (Real.pi / 2)) := by
  intro x hx p₁ hp₁ p₂ hp₂ hp
  dsimp only
  have h2x_pos : 0 < 2 * x := mul_pos two_pos hx.1
  have h2x_lt : 2 * x < Real.pi := by linarith [hx.2]
  have hpow_lt : (2 * x) ^ q < Real.pi ^ q := Real.rpow_lt_rpow h2x_pos.le h2x_lt hq
  have hdiff_pos : 0 < Real.pi ^ q - (2 * x) ^ q := sub_pos.mpr hpow_lt
  simp only [jordanPhi_apply]
  nlinarith

/-- Partial derivative of `q ↦ jordanPhi p q x` for `x > 0`. -/
theorem hasDerivAt_jordanPhi_q {p q x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r ↦ jordanPhi p r x)
      (p * ((2 * x) ^ q * Real.log (2 * x) - Real.pi ^ q * Real.log Real.pi)) q := by
  simp only [jordanPhi_apply]
  have h1 := Real.hasStrictDerivAt_const_rpow Real.pi_pos q |>.hasDerivAt
  have h2 := Real.hasStrictDerivAt_const_rpow (mul_pos two_pos hx) q |>.hasDerivAt
  have h3 := ((h1.sub h2).const_mul p).const_sub (Real.sinc x - 2 / Real.pi)
  refine h3.congr_deriv ?_
  ring

/-- For every fixed `p > 0`, `jordanPhi p q x` is decreasingly stratified with respect to
`q ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem jordanPhi_decreasinglyStratified_exp {p : ℝ} (hp : 0 < p) :
    DecreasinglyStratifiedOn (fun q x ↦ jordanPhi p q x) (Ioi 0) (Ioo 0 (Real.pi / 2)) := by
  intro x hx
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun q _ ↦ (hasDerivAt_jordanPhi_q (p := p) (q := q) hx.1).continuousAt.continuousWithinAt)
    fun q hq ↦ ?_
  rw [interior_Ioi] at hq
  rw [(hasDerivAt_jordanPhi_q (p := p) (q := q) hx.1).deriv]
  have h2x_pos : 0 < 2 * x := mul_pos two_pos hx.1
  have h2x_lt : 2 * x < Real.pi := by linarith [hx.2]
  have hpi_gt_one : 1 < Real.pi := by linarith [Real.two_le_pi]
  have hpi_term : 0 < Real.pi ^ q * Real.log Real.pi :=
    mul_pos (Real.rpow_pos_of_pos Real.pi_pos q) (Real.log_pos hpi_gt_one)
  have hlt : (2 * x) ^ q * Real.log (2 * x) < Real.pi ^ q * Real.log Real.pi := by
    rcases le_or_gt (2 * x) 1 with hle | hgt
    · have hlog_le : Real.log (2 * x) ≤ 0 := Real.log_nonpos h2x_pos.le hle
      have hnonpos : (2 * x) ^ q * Real.log (2 * x) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg h2x_pos.le q) hlog_le
      exact hnonpos.trans_lt hpi_term
    · have hpow_lt : (2 * x) ^ q < Real.pi ^ q := Real.rpow_lt_rpow h2x_pos.le h2x_lt hq
      have hlog_lt : Real.log (2 * x) < Real.log Real.pi := Real.log_lt_log h2x_pos h2x_lt
      exact mul_lt_mul'' hpow_lt hlog_lt (Real.rpow_nonneg h2x_pos.le q)
        (Real.log_pos hgt).le
  exact mul_neg_of_pos_of_neg hp (sub_neg.mpr hlt)

/-- The upper-branch family `jordanPhiA q x` is decreasingly stratified with respect to
`q ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem jordanPhiA_decreasinglyStratified :
    DecreasinglyStratifiedOn jordanPhiA (Ioi 0) (Ioo 0 (Real.pi / 2)) := by
  intro x hx q₁ _ q₂ _ hq
  dsimp only
  rw [jordanPhiA_eq hx.1.le, jordanPhiA_eq hx.1.le]
  have hbase_pos : 0 < 2 * x / Real.pi := div_pos (mul_pos two_pos hx.1) Real.pi_pos
  have hbase_lt : 2 * x / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [hx.2])
  have hcoeff_pos : 0 < 1 - 2 / Real.pi := by
    rw [sub_pos, div_lt_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hpow_lt : (2 * x / Real.pi) ^ q₂ < (2 * x / Real.pi) ^ q₁ :=
    Real.rpow_lt_rpow_of_exponent_gt hbase_pos hbase_lt hq
  nlinarith

/-- Derivative of `q ↦ jordanPhiA q x` for `x > 0`. -/
theorem hasDerivAt_jordanPhiA_q {q x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r ↦ jordanPhiA r x)
      ((1 - 2 / Real.pi) * (2 * x / Real.pi) ^ q * Real.log (2 * x / Real.pi)) q := by
  have heq : (fun r ↦ jordanPhiA r x) =
      fun r ↦ Real.sinc x - 1 + (2 * x / Real.pi) ^ r * (1 - 2 / Real.pi) := by
    ext r
    exact jordanPhiA_eq hx.le
  rw [heq]
  have hbase : 0 < 2 * x / Real.pi := div_pos (mul_pos two_pos hx) Real.pi_pos
  have hd := ((Real.hasStrictDerivAt_const_rpow hbase q).hasDerivAt.mul_const
    (1 - 2 / Real.pi)).const_add (Real.sinc x - 1)
  refine hd.congr_deriv ?_
  ring

/-- Derivative of `q ↦ jordanPhiB q x` for `q ≠ 0` and `x > 0`. -/
theorem hasDerivAt_jordanPhiB_q {q x : ℝ} (hq : q ≠ 0) (hx : 0 < x) :
    HasDerivAt (fun r ↦ jordanPhiB r x)
      (2 / (q ^ 2 * Real.pi) * (2 * x / Real.pi) ^ q *
        (Real.log ((2 * x / Real.pi) ^ q) + (Real.pi / (2 * x)) ^ q - 1)) q := by
  have heq : (fun r ↦ jordanPhiB r x) =ᶠ[𝓝 q]
      fun r ↦ Real.sinc x - 2 / Real.pi - 2 / Real.pi * r⁻¹ +
        2 / Real.pi * (r⁻¹ * (2 * x / Real.pi) ^ r) := by
    filter_upwards [eventually_ne_nhds hq] with r hr
    rw [jordanPhiB_eq hr hx.le]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hne : Real.pi ≠ 0 := hpi.ne'
    have hpiq : Real.pi ^ r ≠ 0 := (Real.rpow_pos_of_pos hpi r).ne'
    have hpow1 : Real.pi ^ (r + 1) = Real.pi ^ r * Real.pi :=
      Real.rpow_add hpi r 1 |>.trans (by rw [Real.rpow_one])
    have hpow2 : (2 : ℝ) ^ (r + 1) = 2 ^ r * 2 :=
      Real.rpow_add two_pos r 1 |>.trans (by rw [Real.rpow_one])
    have hpow3 : (2 * x / Real.pi) ^ r = 2 ^ r * x ^ r / Real.pi ^ r := by
      rw [Real.div_rpow (by positivity) hpi.le r, Real.mul_rpow (z := r) zero_le_two hx.le]
    rw [hpow1, hpow2, hpow3]
    field_simp [hr, hne, hpiq]
  have hbase : 0 < 2 * x / Real.pi := div_pos (mul_pos two_pos hx) Real.pi_pos
  have hinv : HasDerivAt (fun r : ℝ ↦ r⁻¹) (-(q ^ 2)⁻¹) q := hasDerivAt_inv hq
  have hrpow : HasDerivAt (fun r : ℝ ↦ (2 * x / Real.pi) ^ r)
      ((2 * x / Real.pi) ^ q * Real.log (2 * x / Real.pi)) q :=
    (Real.hasStrictDerivAt_const_rpow hbase q).hasDerivAt
  have hprod : HasDerivAt (fun r : ℝ ↦ r⁻¹ * (2 * x / Real.pi) ^ r)
      (-(q ^ 2)⁻¹ * (2 * x / Real.pi) ^ q +
        q⁻¹ * ((2 * x / Real.pi) ^ q * Real.log (2 * x / Real.pi))) q :=
    hinv.mul hrpow
  have htot := ((hinv.const_mul (2 / Real.pi)).const_sub (Real.sinc x - 2 / Real.pi)).add
    (hprod.const_mul (2 / Real.pi))
  refine htot.congr_of_eventuallyEq heq |>.congr_deriv ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hne : Real.pi ≠ 0 := hpi.ne'
  have hxne : x ≠ 0 := hx.ne'
  have hlog : Real.log ((2 * x / Real.pi) ^ q) = q * Real.log (2 * x / Real.pi) :=
    Real.log_rpow hbase q
  have hinv_pow : (Real.pi / (2 * x)) ^ q = ((2 * x / Real.pi) ^ q)⁻¹ := by
    rw [← Real.inv_rpow hbase.le q, inv_div]
  have hpow_ne : (2 * x / Real.pi) ^ q ≠ 0 := (Real.rpow_pos_of_pos hbase q).ne'
  rw [hlog, hinv_pow]
  field_simp [hq, hne, hxne, hpow_ne]
  ring

/-- The lower-branch family `jordanPhiB q x` is increasingly stratified with respect to
`q ∈ (0, ∞)` on `(0, π / 2)`. -/
theorem jordanPhiB_increasinglyStratified :
    IncreasinglyStratifiedOn jordanPhiB (Ioi 0) (Ioo 0 (Real.pi / 2)) := by
  intro x hx
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun q hq ↦
      (hasDerivAt_jordanPhiB_q (q := q) (ne_of_gt hq) hx.1).continuousAt.continuousWithinAt)
    fun q hq ↦ ?_
  rw [interior_Ioi] at hq
  rw [(hasDerivAt_jordanPhiB_q (q := q) hq.ne' hx.1).deriv]
  have hbase : 0 < 2 * x / Real.pi := div_pos (mul_pos two_pos hx.1) Real.pi_pos
  have hbase_lt : 2 * x / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [hx.2])
  have ht_pos : 0 < (2 * x / Real.pi) ^ q := Real.rpow_pos_of_pos hbase q
  have ht_lt : (2 * x / Real.pi) ^ q < 1 := Real.rpow_lt_one hbase.le hbase_lt hq
  have hinv_gt : 1 < ((2 * x / Real.pi) ^ q)⁻¹ := (one_lt_inv₀ ht_pos).mpr ht_lt
  have hlog_lt : Real.log ((2 * x / Real.pi) ^ q)⁻¹ < ((2 * x / Real.pi) ^ q)⁻¹ - 1 :=
    Real.log_lt_sub_one_of_pos (inv_pos.mpr ht_pos) hinv_gt.ne'
  rw [Real.log_inv] at hlog_lt
  have hinv_pow : (Real.pi / (2 * x)) ^ q = ((2 * x / Real.pi) ^ q)⁻¹ := by
    rw [← Real.inv_rpow hbase.le q, inv_div]
  have hg_pos : 0 < Real.log ((2 * x / Real.pi) ^ q) + (Real.pi / (2 * x)) ^ q - 1 := by
    rw [hinv_pow]
    linarith
  have hpre_pos : 0 < 2 / (q ^ 2 * Real.pi) * (2 * x / Real.pi) ^ q :=
    mul_pos (div_pos two_pos (mul_pos (sq_pos_of_pos hq) Real.pi_pos)) ht_pos
  exact mul_pos hpre_pos hg_pos

/-! ### Shared Numerical Thresholds on `π` -/

/-- `1.75193 < 2 / (π - 2)`. -/
theorem two_div_pi_sub_two_gt : (1.75193 : ℝ) < 2 / (Real.pi - 2) := by
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- `2 / (π - 2) < 1.75194`. -/
theorem two_div_pi_sub_two_lt : 2 / (Real.pi - 2) < (1.75194 : ℝ) := by
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

/-- `2 / (π - 2) < 2`. -/
theorem two_div_pi_sub_two_lt_two : 2 / (Real.pi - 2) < 2 :=
  two_div_pi_sub_two_lt.trans (by norm_num)

/-- `1.46740 < π ^ 2 / 4 - 1`. -/
theorem pi_sq_div_four_sub_one_gt : (1.46740 : ℝ) < Real.pi ^ 2 / 4 - 1 := by
  have hpi1 : 3.141592 < Real.pi := Real.pi_gt_d6
  nlinarith

/-- `π ^ 2 / 4 - 1 < 1.46741`. -/
theorem pi_sq_div_four_sub_one_lt : Real.pi ^ 2 / 4 - 1 < (1.46741 : ℝ) := by
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi2 : Real.pi < 3.141593 := Real.pi_lt_d6
  nlinarith

/-- `1 < π ^ 2 / 4 - 1`. -/
theorem one_lt_pi_sq_div_four_sub_one : 1 < Real.pi ^ 2 / 4 - 1 :=
  (by norm_num : (1 : ℝ) < 1.46740).trans pi_sq_div_four_sub_one_gt

/-- `π ^ 2 / 4 - 1 < 2 / (π - 2)`. -/
theorem pi_sq_div_four_sub_one_lt_two_div_pi_sub_two :
    Real.pi ^ 2 / 4 - 1 < 2 / (Real.pi - 2) :=
  pi_sq_div_four_sub_one_lt.trans ((by norm_num : (1.46741 : ℝ) < 1.75193).trans
    two_div_pi_sub_two_gt)

end Papers.arxiv_2403_19693
