

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, "A Picard
   little theorem for entire functions of matrices", arXiv:2412.08678,
   https://arxiv.org/abs/2412.08678, DOI: https://doi.org/10.4171/EM/562. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.LaurentMatrixCalculus
public import PaperLib.Analysis.Nevanlinna.AttainedRamification
public import Papers.arxiv_2412_08678.MainTheorem

import PaperLib.Analysis.MeromorphicDifference.MatrixExponential
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Laurent Functional Calculus Remark on `GL_n(ℂ)`

This module formalizes the Section 3 Laurent-calculus Remark (`main.tex:307-322`) of Oleg
Mushkarov and Nikolai Nikolov, *"A Picard little theorem for entire functions of matrices"*
(`Elem. Math.` 81 (2026), 34–39, `arXiv:2412.08678`, DOI `10.4171/EM/562`), rebased directly on
`Complex.evalUnitMatrix` (`TauCeti.circleLaurentCoeff`), `Matrix.exists_exp_eq_of_isUnit_complex`
(`PaperLib.Analysis.MeromorphicDifference.MatrixExponential`), and `MainTheorem`:

* `laurent_evalUnitMatrix_range_eq`:
  `Set.range (Complex.evalUnitMatrix f) = Set.range (Matrix.entireEval (f ∘ Complex.exp))`.
* `isAttainedTotallyRamifiedOnPunctured_iff_comp_exp`: correspondence of ramified values on
  `ℂ \ {0}` with `f ∘ Complex.exp`.
* Scalar Picard/ramification consequences (`laurent_at_most_one_omitted`,
  `laurent_at_most_two_ramified`, `laurent_no_ramified_if_omits`) and the four-part `GL_n(ℂ)`
  analog (`remark_laurent_part1_omits` through `remark_laurent_part4_dim_two`), including the
  unconditional `n : ℕ` claims of part (iii), `.Nonempty` for `2 ≤ n`
  (`remark_laurent_part3_nonempty`), and the `n = 1` counterexample
  `remark_laurent_part3_dim_one_empty_counterexample` (`README.md#formalization-notes` #4).
* `remark_laurent_joint_nonvacuity`: simultaneous witness across parts (i)–(iv).
-/

public section

namespace Papers.arxiv_2412_08678

section LaurentRemark

/-- A value `a : ℂ` is an *attained totally ramified value on the punctured plane `ℂ \ {0}`* for
`f : ℂ → ℂ` if `a = f w` for some `w ≠ 0` and every `w ≠ 0` with `f w = a` satisfies
`deriv f w = 0`. -/
def isAttainedTotallyRamifiedOnPunctured (f : ℂ → ℂ) (a : ℂ) : Prop :=
  (∃ w : ℂ, w ≠ 0 ∧ f w = a) ∧ ∀ w : ℂ, w ≠ 0 → f w = a → deriv f w = 0

/-- Definitional expansion of `isAttainedTotallyRamifiedOnPunctured`. -/
theorem isAttainedTotallyRamifiedOnPunctured_def (f : ℂ → ℂ) (a : ℂ) :
    isAttainedTotallyRamifiedOnPunctured f a ↔
      (∃ w : ℂ, w ≠ 0 ∧ f w = a) ∧ ∀ w : ℂ, w ≠ 0 → f w = a → deriv f w = 0 := by
  rfl

/-- Characterization of `isAttainedTotallyRamifiedOnPunctured`. -/
@[simp]
theorem isAttainedTotallyRamifiedOnPunctured_iff (f : ℂ → ℂ) (a : ℂ) :
    isAttainedTotallyRamifiedOnPunctured f a ↔
      (∃ w : ℂ, w ≠ 0 ∧ f w = a) ∧ ∀ w : ℂ, w ≠ 0 → f w = a → deriv f w = 0 := by
  rfl

/-- The set of all attained totally ramified values of `f : ℂ → ℂ` on `ℂ \ {0}`. -/
def attainedTotallyRamifiedValuesOnPunctured (f : ℂ → ℂ) : Set ℂ :=
  {a : ℂ | isAttainedTotallyRamifiedOnPunctured f a}

/-- Definitional expansion of `attainedTotallyRamifiedValuesOnPunctured`. -/
theorem attainedTotallyRamifiedValuesOnPunctured_def (f : ℂ → ℂ) :
    attainedTotallyRamifiedValuesOnPunctured f =
      {a : ℂ | isAttainedTotallyRamifiedOnPunctured f a} := by
  rfl

/-- Membership characterization for `attainedTotallyRamifiedValuesOnPunctured`. -/
@[simp, grind =]
theorem mem_attainedTotallyRamifiedValuesOnPunctured {f : ℂ → ℂ} {a : ℂ} :
    a ∈ attainedTotallyRamifiedValuesOnPunctured f ↔
      isAttainedTotallyRamifiedOnPunctured f a := by
  rfl

/-- The exceptional Jordan locus `S^f_a` for the Laurent functional calculus
`Complex.evalUnitMatrix f : GL_n(ℂ) → M_n(ℂ)`. -/
noncomputable def exceptionalUnitJordanSet (n : ℕ) (f : ℂ → ℂ) (a : ℂ) :
    Set (Matrix (Fin n) (Fin n) ℂ) :=
  nonTrivialJordanSet n a \
    Set.range (Complex.evalUnitMatrix f :
      (Matrix (Fin n) (Fin n) ℂ)ˣ → Matrix (Fin n) (Fin n) ℂ)

/-- Definitional expansion of `exceptionalUnitJordanSet`. -/
theorem exceptionalUnitJordanSet_def (n : ℕ) (f : ℂ → ℂ) (a : ℂ) :
    exceptionalUnitJordanSet n f a =
      nonTrivialJordanSet n a \
        Set.range (Complex.evalUnitMatrix f :
          (Matrix (Fin n) (Fin n) ℂ)ˣ → Matrix (Fin n) (Fin n) ℂ) := by
  rfl

/-- Membership characterization for `exceptionalUnitJordanSet`. -/
@[simp, grind =]
theorem mem_exceptionalUnitJordanSet_iff {n : ℕ} {f : ℂ → ℂ} {a : ℂ}
    {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ exceptionalUnitJordanSet n f a ↔
      A ∈ nonTrivialJordanSet n a ∧
        A ∉ Set.range (Complex.evalUnitMatrix f :
          (Matrix (Fin n) (Fin n) ℂ)ˣ → Matrix (Fin n) (Fin n) ℂ) := by
  rfl

private lemma differentiable_comp_exp {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ) :
    Differentiable ℂ (f ∘ Complex.exp) :=
  fun z ↦ (hf.differentiableAt (isOpen_compl_singleton.mem_nhds
    (Complex.exp_ne_zero z))).comp z (Complex.differentiable_exp z)

private lemma not_const_comp_exp_iff {f : ℂ → ℂ} :
    (¬ ∃ c : ℂ, ∀ z : ℂ, (f ∘ Complex.exp) z = c) ↔
      (¬ ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → f w = c) := by
  refine not_congr ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun w hw ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c, fun z ↦ ?_⟩⟩
  · simpa [Complex.exp_log hw] using hc (Complex.log w)
  · exact hc (Complex.exp z) (Complex.exp_ne_zero z)

private lemma exists_ne_of_not_const_comp_exp {f : ℂ → ℂ}
    (hnc : ¬ ∃ c : ℂ, ∀ z : ℂ, (f ∘ Complex.exp) z = c) :
    ∃ z w : ℂ, (f ∘ Complex.exp) z ≠ (f ∘ Complex.exp) w := by
  by_contra! h
  exact hnc ⟨(f ∘ Complex.exp) 0, fun w ↦ (h 0 w).symm⟩

/-- **Laurent range identity (`main.tex:321-322`)**: for `f : ℂ → ℂ` complex differentiable on
`ℂ \ {0}`, `Set.range (Complex.evalUnitMatrix f)` equals
`Set.range (Matrix.entireEval (f ∘ Complex.exp))`. -/
theorem laurent_evalUnitMatrix_range_eq {n : ℕ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ) :
    Set.range (Complex.evalUnitMatrix f :
        (Matrix (Fin n) (Fin n) ℂ)ˣ → Matrix (Fin n) (Fin n) ℂ) =
      Set.range (Matrix.entireEval (f ∘ Complex.exp) :
        Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := by
  ext A
  simp only [Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨U, rfl⟩
    obtain ⟨X, hX⟩ := Matrix.exists_exp_eq_of_isUnit_complex U.isUnit
    exact ⟨X, (Complex.evalUnitMatrix_eq_entireEval_comp_exp hf U X hX.symm).symm⟩
  · rintro ⟨X, rfl⟩
    have hmul1 : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
      rw [← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    have hmul2 : NormedSpace.exp (-X) * NormedSpace.exp X = 1 := by
      rw [← Matrix.exp_add_of_commute (-X) X (Commute.refl X).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]
    let U : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨NormedSpace.exp X, NormedSpace.exp (-X), hmul1, hmul2⟩
    exact ⟨U, Complex.evalUnitMatrix_eq_entireEval_comp_exp hf U X rfl⟩

/-- Under `f` holomorphic on `ℂ \ {0}`, `exceptionalUnitJordanSet n f a` coincides with
`exceptionalJordanSet n (f ∘ Complex.exp) a`. -/
theorem exceptionalUnitJordanSet_eq_comp_exp {n : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) (a : ℂ) :
    exceptionalUnitJordanSet n f a = exceptionalJordanSet n (f ∘ Complex.exp) a := by
  rw [exceptionalUnitJordanSet_def, exceptionalJordanSet_def, laurent_evalUnitMatrix_range_eq hf]

/-- **Ramified-value correspondence (`main.tex:315-318`)**: for `f : ℂ → ℂ` holomorphic on
`ℂ \ {0}`, `a` is an attained totally ramified value of `f` on `ℂ \ {0}` if and only if
`Complex.IsAttainedTotallyRamified (f ∘ Complex.exp) a`. -/
theorem isAttainedTotallyRamifiedOnPunctured_iff_comp_exp {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) (a : ℂ) :
    isAttainedTotallyRamifiedOnPunctured f a ↔
      Complex.IsAttainedTotallyRamified (f ∘ Complex.exp) a := by
  rw [isAttainedTotallyRamifiedOnPunctured_iff, Complex.isAttainedTotallyRamified_iff]
  have hderiv_comp (z : ℂ) :
      deriv (f ∘ Complex.exp) z = deriv f (Complex.exp z) * Complex.exp z := by
    have hf_at : DifferentiableAt ℂ f (Complex.exp z) :=
      hf.differentiableAt (isOpen_compl_singleton.mem_nhds (Complex.exp_ne_zero z))
    exact (hf_at.hasDerivAt.comp z (Complex.hasDerivAt_exp z)).deriv
  refine and_congr ?_ ?_
  · refine ⟨fun ⟨w, hw, hfw⟩ ↦ ⟨Complex.log w, ?_⟩, fun ⟨z, hfz⟩ ↦ ⟨Complex.exp z, ?_, hfz⟩⟩
    · simpa [Function.comp_apply, Complex.exp_log hw] using hfw
    · exact Complex.exp_ne_zero z
  · refine ⟨fun h z hfz ↦ ?_, fun h w hw hfw ↦ ?_⟩
    · rw [hderiv_comp, h (Complex.exp z) (Complex.exp_ne_zero z) hfz, zero_mul]
    · have hlog :=
        h (Complex.log w) (by simpa [Function.comp_apply, Complex.exp_log hw] using hfw)
      rw [hderiv_comp, Complex.exp_log hw] at hlog
      exact (mul_eq_zero.mp hlog).resolve_right hw

/-- Set equality between `attainedTotallyRamifiedValuesOnPunctured f` and
`Complex.attainedTotallyRamifiedValues (f ∘ Complex.exp)`. -/
theorem attainedTotallyRamifiedValuesOnPunctured_eq_comp_exp {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) :
    attainedTotallyRamifiedValuesOnPunctured f =
      Complex.attainedTotallyRamifiedValues (f ∘ Complex.exp) := by
  ext a
  rw [mem_attainedTotallyRamifiedValuesOnPunctured, Complex.mem_attainedTotallyRamifiedValues]
  exact isAttainedTotallyRamifiedOnPunctured_iff_comp_exp hf a

/-- Any non-constant holomorphic function on `ℂ \ {0}` omits at most one complex value. -/
theorem laurent_at_most_one_omitted {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hnc : ¬ ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → f w = c) :
    (f '' ({0} : Set ℂ)ᶜ)ᶜ.Subsingleton := by
  have him : f '' ({0} : Set ℂ)ᶜ = Set.range (f ∘ Complex.exp) := by
    ext a
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_range,
      Function.comp_apply]
    exact ⟨fun ⟨w, hw, hfw⟩ ↦ ⟨Complex.log w, by rwa [Complex.exp_log hw]⟩,
      fun ⟨z, hfz⟩ ↦ ⟨Complex.exp z, Complex.exp_ne_zero z, hfz⟩⟩
  rw [him]
  exact Complex.subsingleton_compl_range_of_differentiable (differentiable_comp_exp hf)
    (exists_ne_of_not_const_comp_exp (not_const_comp_exp_iff.mpr hnc))

/-- Any holomorphic function on `ℂ \ {0}` has at most two attained totally ramified values on
`ℂ \ {0}`. -/
theorem laurent_at_most_two_ramified {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ) :
    (attainedTotallyRamifiedValuesOnPunctured f).ncard ≤ 2 := by
  rw [attainedTotallyRamifiedValuesOnPunctured_eq_comp_exp hf]
  exact fact6_ncard_attainedTotallyRamifiedValues_le_two (differentiable_comp_exp hf)

/-- A non-constant holomorphic function on `ℂ \ {0}` omitting a value `a : ℂ` on `ℂ \ {0}` has no
attained totally ramified values on `ℂ \ {0}`. -/
theorem laurent_no_ramified_if_omits {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hnc : ¬ ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → f w = c) {a : ℂ} (ha : ∀ w : ℂ, w ≠ 0 → f w ≠ a)
    (b : ℂ) :
    ¬ isAttainedTotallyRamifiedOnPunctured f b := by
  rw [isAttainedTotallyRamifiedOnPunctured_iff_comp_exp hf]
  exact fact7_not_isAttainedTotallyRamified_of_omits (differentiable_comp_exp hf)
    (not_const_comp_exp_iff.mpr hnc) (fun z ↦ ha (Complex.exp z) (Complex.exp_ne_zero z)) b

/-- **Remark (`GL_n(ℂ)` analog of Theorem 1 (i), `main.tex:318-322`)**: if `f` is non-constant
holomorphic on `ℂ \ {0}` and omits `a` on `ℂ \ {0}`, then
`Set.range (Complex.evalUnitMatrix f) = (eigenvalueMatrixSet n a)ᶜ`. -/
theorem remark_laurent_part1_omits {n : ℕ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hnc : ¬ ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → f w = c) {a : ℂ} (ha : ∀ w : ℂ, w ≠ 0 → f w ≠ a) :
    Set.range (Complex.evalUnitMatrix f :
        (Matrix (Fin n) (Fin n) ℂ)ˣ → Matrix (Fin n) (Fin n) ℂ) =
      (eigenvalueMatrixSet n a)ᶜ := by
  rw [laurent_evalUnitMatrix_range_eq hf]
  exact theorem1_part1_omits (differentiable_comp_exp hf) (not_const_comp_exp_iff.mpr hnc)
    (fun z ↦ ha (Complex.exp z) (Complex.exp_ne_zero z))

/-- **Remark (`GL_n(ℂ)` analog of Theorem 1 (ii), `main.tex:318-322`)**: if `f` is holomorphic on
`ℂ \ {0}`, attains every complex value on `ℂ \ {0}`, and has no attained totally ramified values
on `ℂ \ {0}`, then `Set.range (Complex.evalUnitMatrix f) = Set.univ`. -/
theorem remark_laurent_part2_surjective {n : ℕ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hsurj : ∀ a : ℂ, ∃ w : ℂ, w ≠ 0 ∧ f w = a)
    (hno : attainedTotallyRamifiedValuesOnPunctured f = ∅) :
    Set.range (Complex.evalUnitMatrix f :
        (Matrix (Fin n) (Fin n) ℂ)ˣ → Matrix (Fin n) (Fin n) ℂ) =
      Set.univ := by
  rw [laurent_evalUnitMatrix_range_eq hf]
  refine theorem1_part2_surjective (differentiable_comp_exp hf) (fun a ↦ ?_) ?_
  · obtain ⟨w, hw, hfw⟩ := hsurj a
    exact ⟨Complex.log w, by simpa [Function.comp_apply, Complex.exp_log hw] using hfw⟩
  · rwa [← attainedTotallyRamifiedValuesOnPunctured_eq_comp_exp hf]

/-- **Remark (`GL_n(ℂ)` analog of Theorem 1 (iii), unconditional claims, `main.tex:318-322`)**: for
every `n : ℕ` and a non-constant holomorphic function `f` on `ℂ \ {0}` with a single attained
totally ramified value `a` on `ℂ \ {0}`, `Set.range (Complex.evalUnitMatrix f) =
(exceptionalUnitJordanSet n f a)ᶜ`, `exceptionalUnitJordanSet n f a ⊆ nonTrivialJordanSet n a`,
and equality holds iff every nonzero root `w` of `f(w) = a` has analytic order at least `n`. -/
theorem remark_laurent_part3_one_ramified {n : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) (hnc : ¬ ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → f w = c) {a : ℂ}
    (hrv : attainedTotallyRamifiedValuesOnPunctured f = {a}) :
    Set.range (Complex.evalUnitMatrix f :
          (Matrix (Fin n) (Fin n) ℂ)ˣ → Matrix (Fin n) (Fin n) ℂ) =
        (exceptionalUnitJordanSet n f a)ᶜ ∧
      exceptionalUnitJordanSet n f a ⊆ nonTrivialJordanSet n a ∧
      (exceptionalUnitJordanSet n f a = nonTrivialJordanSet n a ↔
        ∀ w : ℂ, w ≠ 0 → f w = a → (n : ENat) ≤ analyticOrderAt (fun u ↦ f u - a) w) := by
  have hg_diff := differentiable_comp_exp hf
  have hg_nc := not_const_comp_exp_iff.mpr hnc
  have hg_rv : Complex.attainedTotallyRamifiedValues (f ∘ Complex.exp) = {a} := by
    rwa [← attainedTotallyRamifiedValuesOnPunctured_eq_comp_exp hf]
  have h1 := theorem1_part3_one_ramified (n := n) hg_diff hg_nc hg_rv
  rw [laurent_evalUnitMatrix_range_eq hf, exceptionalUnitJordanSet_eq_comp_exp hf a]
  refine ⟨h1.1, h1.2.1, h1.2.2.trans ?_⟩
  have hne_g : f ∘ Complex.exp ≠ fun _ ↦ a := fun heq ↦ hg_nc ⟨a, fun z ↦ congrFun heq z⟩
  have hord_eq (z : ℂ) :
      (ValueDistribution.zeroMultiplicity (fun v ↦ (f ∘ Complex.exp) v - a) z : ENat) =
        analyticOrderAt (fun u ↦ f u - a) (Complex.exp z) := by
    rw [← analyticOrderAt_sub_eq_zeroMultiplicity hg_diff hne_g z]
    have hcomp_fun :
        (fun v : ℂ ↦ (f ∘ Complex.exp) v - a) = (fun u : ℂ ↦ f u - a) ∘ Complex.exp := rfl
    rw [hcomp_fun]
    exact analyticOrderAt_comp_of_deriv_ne_zero (Complex.differentiable_exp.analyticAt z)
      (by simp [Complex.deriv_exp])
  refine ⟨fun hz w hw hfw ↦ ?_, fun hw z hfz ↦ ?_⟩
  · have hle : n ≤ ValueDistribution.zeroMultiplicity (fun v ↦ (f ∘ Complex.exp) v - a)
        (Complex.log w) :=
      hz (Complex.log w) (by simpa [Function.comp_apply, Complex.exp_log hw] using hfw)
    have hle_e : (n : ENat) ≤
        (ValueDistribution.zeroMultiplicity (fun v ↦ (f ∘ Complex.exp) v - a)
          (Complex.log w) : ENat) := by
      exact_mod_cast hle
    rw [hord_eq (Complex.log w), Complex.exp_log hw] at hle_e
    exact hle_e
  · have hle_e := hw (Complex.exp z) (Complex.exp_ne_zero z) hfz
    rw [← hord_eq z] at hle_e
    exact_mod_cast hle_e

/-- **Remark (`GL_n(ℂ)` analog of Theorem 1 (iii), non-emptiness for `n ≥ 2`)**: when `2 ≤ n`
and `a` is an attained totally ramified value of `f` on `ℂ \ {0}`,
`exceptionalUnitJordanSet n f a` is non-empty. -/
theorem remark_laurent_part3_nonempty {n : ℕ} (hn : 2 ≤ n) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) {a : ℂ}
    (ha : isAttainedTotallyRamifiedOnPunctured f a) :
    (exceptionalUnitJordanSet n f a).Nonempty := by
  rw [exceptionalUnitJordanSet_eq_comp_exp hf a]
  exact theorem1_part3_nonempty hn (differentiable_comp_exp hf)
    ((isAttainedTotallyRamifiedOnPunctured_iff_comp_exp hf a).mp ha)

/-- Counterexample falsifying `∅ ≠ S^f_a` in the `GL_n(ℂ)` Remark (iii) (`main.tex:318-322`) at
`n = 1`: `f(z) = (z⁻¹ - 1) ^ 2` has `attainedTotallyRamifiedValuesOnPunctured f = {0}`, yet
for `n = 1` its image is `Set.univ` and `exceptionalUnitJordanSet 1 f 0 = ∅`
(`README.md#formalization-notes` #4). -/
theorem remark_laurent_part3_dim_one_empty_counterexample :
    let f : ℂ → ℂ := fun z ↦ (z⁻¹ - 1) ^ 2
    DifferentiableOn ℂ f {0}ᶜ ∧
      (¬ ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → f w = c) ∧
      attainedTotallyRamifiedValuesOnPunctured f = {0} ∧
      Set.range (Complex.evalUnitMatrix f :
        (Matrix (Fin 1) (Fin 1) ℂ)ˣ → Matrix (Fin 1) (Fin 1) ℂ) = Set.univ ∧
      exceptionalUnitJordanSet 1 f 0 = ∅ := by
  let f : ℂ → ℂ := fun z ↦ (z⁻¹ - 1) ^ 2
  have hf_diff : DifferentiableOn ℂ f {0}ᶜ := fun z hz ↦
    (((differentiableAt_inv hz).sub_const 1).pow 2).differentiableWithinAt
  have hf_nc : ¬ ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → f w = c := by
    rintro ⟨c, hc⟩
    have h1 := hc 1 (by norm_num)
    have h2 := hc (2⁻¹) (by norm_num)
    simp only [f, inv_one, inv_inv] at h1 h2
    norm_num at h1 h2
    exact (by norm_num : (0 : ℂ) ≠ 1) (h1.trans h2.symm)
  have hf_deriv (w : ℂ) (hw : w ≠ 0) :
      deriv f w = 2 * (w⁻¹ - 1) * -(w ^ 2)⁻¹ := by
    have hd_in : HasDerivAt (fun z : ℂ ↦ z⁻¹ - 1) (-(w ^ 2)⁻¹) w :=
      (hasDerivAt_inv hw).sub_const 1
    have hd_sq : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * (w⁻¹ - 1)) (w⁻¹ - 1) := by
      simpa using hasDerivAt_pow 2 (w⁻¹ - 1)
    exact (hd_sq.comp w hd_in).deriv
  have hf_rv : attainedTotallyRamifiedValuesOnPunctured f = {0} := by
    ext a
    rw [mem_attainedTotallyRamifiedValuesOnPunctured, isAttainedTotallyRamifiedOnPunctured_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨w, hw0, hfw⟩, hd⟩
      have hd0 := hd w hw0 hfw
      rw [hf_deriv w hw0] at hd0
      have hfac1 : (-(w ^ 2)⁻¹ : ℂ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hw0))
      have hw1 : w⁻¹ - 1 = 0 := by
        rcases mul_eq_zero.mp hd0 with h2 | hneg
        · exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        · exact absurd hneg hfac1
      rw [← hfw]
      simp [f, hw1]
    · rintro rfl
      refine ⟨⟨1, one_ne_zero, by simp [f]⟩, fun w hw0 hfw ↦ ?_⟩
      have hw1 : w⁻¹ - 1 = 0 := sq_eq_zero_iff.mp hfw
      rw [hf_deriv w hw0, hw1, mul_zero, zero_mul]
  have hp3 := remark_laurent_part3_one_ramified (n := 1) hf_diff hf_nc hf_rv
  have hemp : exceptionalUnitJordanSet 1 f 0 = ∅ :=
    Set.eq_empty_of_subset_empty (hp3.2.1.trans (nonTrivialJordanSet_one 0).le)
  have hrange : Set.range (Complex.evalUnitMatrix f :
      (Matrix (Fin 1) (Fin 1) ℂ)ˣ → Matrix (Fin 1) (Fin 1) ℂ) = Set.univ := by
    rw [hp3.1, hemp, Set.compl_empty]
  exact ⟨hf_diff, hf_nc, hf_rv, hrange, hemp⟩

/-- **Remark (`GL_n(ℂ)` analog of Theorem 1 (iii), `n = 2`, `main.tex:318-322`)**: for `n = 2`
and a single attained totally ramified value `a` on `ℂ \ {0}`,
`exceptionalUnitJordanSet 2 f a = nonTrivialJordanSet 2 a`. -/
theorem remark_laurent_part3_dim_two {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ)
    (hnc : ¬ ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → f w = c) {a : ℂ}
    (hrv : attainedTotallyRamifiedValuesOnPunctured f = {a}) :
    exceptionalUnitJordanSet 2 f a = nonTrivialJordanSet 2 a := by
  rw [exceptionalUnitJordanSet_eq_comp_exp hf a]
  exact theorem1_part3_dim_two (differentiable_comp_exp hf) (not_const_comp_exp_iff.mpr hnc)
    ((attainedTotallyRamifiedValuesOnPunctured_eq_comp_exp hf).symm.trans hrv)

/-- **Remark (`GL_n(ℂ)` analog of Theorem 1 (iv), `main.tex:318-322`)**: for two distinct
attained totally ramified values `a ≠ b` on `ℂ \ {0}`, `Set.range (Complex.evalUnitMatrix f)`
equals `(exceptionalUnitJordanSet n f a ∪ exceptionalUnitJordanSet n f b)ᶜ`. -/
theorem remark_laurent_part4_two_ramified {n : ℕ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) {a b : ℂ} (hab : a ≠ b)
    (hrv : attainedTotallyRamifiedValuesOnPunctured f = {a, b}) :
    Set.range (Complex.evalUnitMatrix f :
        (Matrix (Fin n) (Fin n) ℂ)ˣ → Matrix (Fin n) (Fin n) ℂ) =
      (exceptionalUnitJordanSet n f a ∪ exceptionalUnitJordanSet n f b)ᶜ := by
  rw [laurent_evalUnitMatrix_range_eq hf, exceptionalUnitJordanSet_eq_comp_exp hf a,
    exceptionalUnitJordanSet_eq_comp_exp hf b]
  exact theorem1_part4_two_ramified (differentiable_comp_exp hf) hab
    ((attainedTotallyRamifiedValuesOnPunctured_eq_comp_exp hf).symm.trans hrv)

/-- **Remark (`GL_n(ℂ)` analog of Theorem 1 (iv), `n ≥ 3`, `main.tex:318-322`)**: for `n ≥ 3`
and two distinct attained totally ramified values `a ≠ b` on `ℂ \ {0}`, both
`exceptionalUnitJordanSet n f a` and `exceptionalUnitJordanSet n f b` are non-empty proper subsets
of `nonTrivialJordanSet n a` and `nonTrivialJordanSet n b`. -/
theorem remark_laurent_part4_ge_three {n : ℕ} (hn : 3 ≤ n) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {0}ᶜ) {a b : ℂ} (hab : a ≠ b)
    (hrv : attainedTotallyRamifiedValuesOnPunctured f = {a, b}) :
    (exceptionalUnitJordanSet n f a).Nonempty ∧
      exceptionalUnitJordanSet n f a ⊂ nonTrivialJordanSet n a ∧
      (exceptionalUnitJordanSet n f b).Nonempty ∧
      exceptionalUnitJordanSet n f b ⊂ nonTrivialJordanSet n b := by
  rw [exceptionalUnitJordanSet_eq_comp_exp hf a, exceptionalUnitJordanSet_eq_comp_exp hf b]
  exact theorem1_part4_ge_three hn (differentiable_comp_exp hf) hab
    ((attainedTotallyRamifiedValuesOnPunctured_eq_comp_exp hf).symm.trans hrv)

/-- **Remark (`GL_n(ℂ)` analog of Theorem 1 (iv), `n = 2`, `main.tex:318-322`)**: for `n = 2`
and two distinct attained totally ramified values `a ≠ b` on `ℂ \ {0}`,
`exceptionalUnitJordanSet 2 f a = nonTrivialJordanSet 2 a` and
`exceptionalUnitJordanSet 2 f b = nonTrivialJordanSet 2 b`. -/
theorem remark_laurent_part4_dim_two {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {0}ᶜ) {a b : ℂ}
    (hab : a ≠ b) (hrv : attainedTotallyRamifiedValuesOnPunctured f = {a, b}) :
    exceptionalUnitJordanSet 2 f a = nonTrivialJordanSet 2 a ∧
      exceptionalUnitJordanSet 2 f b = nonTrivialJordanSet 2 b := by
  rw [exceptionalUnitJordanSet_eq_comp_exp hf a, exceptionalUnitJordanSet_eq_comp_exp hf b]
  exact theorem1_part4_dim_two (differentiable_comp_exp hf) hab
    ((attainedTotallyRamifiedValuesOnPunctured_eq_comp_exp hf).symm.trans hrv)

/-- **Joint non-vacuity for the Laurent `GL_n(ℂ)` Remark**: instantiates parts (i)–(iv) on
concrete Laurent polynomials (`fun z ↦ z⁻¹`, `fun z ↦ z ^ 2 + z⁻¹`, `fun z ↦ (z⁻¹ - 1) ^ 2`, and
`fun z ↦ (z + z⁻¹) / 2` for `n = 2` and `n = 3`). -/
theorem remark_laurent_joint_nonvacuity :
    -- (i) `fun z ↦ z⁻¹` omits `0` on `ℂ \ {0}`
    (Set.range (Complex.evalUnitMatrix (fun z : ℂ ↦ z⁻¹) :
        (Matrix (Fin 2) (Fin 2) ℂ)ˣ → Matrix (Fin 2) (Fin 2) ℂ) =
      (eigenvalueMatrixSet 2 0)ᶜ) ∧
    -- (ii) `fun z ↦ z ^ 2 + z⁻¹` is surjective on `ℂ \ {0}` with no ramified values
    (Set.range (Complex.evalUnitMatrix (fun z : ℂ ↦ z ^ 2 + z⁻¹) :
        (Matrix (Fin 2) (Fin 2) ℂ)ˣ → Matrix (Fin 2) (Fin 2) ℂ) = Set.univ) ∧
    -- (iii) `fun z ↦ (z⁻¹ - 1) ^ 2` has single ramified value `0` (`n = 2` & `n = 3`)
    (Set.range (Complex.evalUnitMatrix (fun z : ℂ ↦ (z⁻¹ - 1) ^ 2) :
        (Matrix (Fin 2) (Fin 2) ℂ)ˣ → Matrix (Fin 2) (Fin 2) ℂ) =
      (exceptionalUnitJordanSet 2 (fun z ↦ (z⁻¹ - 1) ^ 2) 0)ᶜ ∧
      exceptionalUnitJordanSet 2 (fun z ↦ (z⁻¹ - 1) ^ 2) 0 = nonTrivialJordanSet 2 0 ∧
      Set.range (Complex.evalUnitMatrix (fun z : ℂ ↦ (z⁻¹ - 1) ^ 2) :
          (Matrix (Fin 3) (Fin 3) ℂ)ˣ → Matrix (Fin 3) (Fin 3) ℂ) =
        (exceptionalUnitJordanSet 3 (fun z ↦ (z⁻¹ - 1) ^ 2) 0)ᶜ ∧
      (exceptionalUnitJordanSet 3 (fun z ↦ (z⁻¹ - 1) ^ 2) 0).Nonempty ∧
      exceptionalUnitJordanSet 3 (fun z ↦ (z⁻¹ - 1) ^ 2) 0 ⊂ nonTrivialJordanSet 3 0) ∧
    -- (iv) `fun z ↦ (z + z⁻¹) / 2` has two ramified values `1` and `-1` (`n = 2` & `n = 3`)
    (Set.range (Complex.evalUnitMatrix (fun z : ℂ ↦ (z + z⁻¹) / 2) :
        (Matrix (Fin 2) (Fin 2) ℂ)ˣ → Matrix (Fin 2) (Fin 2) ℂ) =
      (exceptionalUnitJordanSet 2 (fun z ↦ (z + z⁻¹) / 2) 1 ∪
        exceptionalUnitJordanSet 2 (fun z ↦ (z + z⁻¹) / 2) (-1))ᶜ ∧
      exceptionalUnitJordanSet 2 (fun z ↦ (z + z⁻¹) / 2) 1 = nonTrivialJordanSet 2 1 ∧
      exceptionalUnitJordanSet 2 (fun z ↦ (z + z⁻¹) / 2) (-1) = nonTrivialJordanSet 2 (-1) ∧
      Set.range (Complex.evalUnitMatrix (fun z : ℂ ↦ (z + z⁻¹) / 2) :
          (Matrix (Fin 3) (Fin 3) ℂ)ˣ → Matrix (Fin 3) (Fin 3) ℂ) =
        (exceptionalUnitJordanSet 3 (fun z ↦ (z + z⁻¹) / 2) 1 ∪
          exceptionalUnitJordanSet 3 (fun z ↦ (z + z⁻¹) / 2) (-1))ᶜ ∧
      (exceptionalUnitJordanSet 3 (fun z ↦ (z + z⁻¹) / 2) 1).Nonempty ∧
      exceptionalUnitJordanSet 3 (fun z ↦ (z + z⁻¹) / 2) 1 ⊂ nonTrivialJordanSet 3 1 ∧
      (exceptionalUnitJordanSet 3 (fun z ↦ (z + z⁻¹) / 2) (-1)).Nonempty ∧
      exceptionalUnitJordanSet 3 (fun z ↦ (z + z⁻¹) / 2) (-1) ⊂
        nonTrivialJordanSet 3 (-1)) := by
  let f1 : ℂ → ℂ := fun z ↦ z⁻¹
  have hf1_diff : DifferentiableOn ℂ f1 {0}ᶜ :=
    fun z hz ↦ (differentiableAt_inv hz).differentiableWithinAt
  have hf1_nc : ¬ ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → f1 w = c := by
    rintro ⟨c, hc⟩
    have h1 := hc 1 (by norm_num)
    have h2 := hc 2 (by norm_num)
    simp only [f1, inv_one] at h1 h2
    exact (by norm_num : (1 : ℂ) ≠ 2⁻¹) (h1.trans h2.symm)
  have hf1_om : ∀ w : ℂ, w ≠ 0 → f1 w ≠ 0 := fun w hw ↦ inv_ne_zero hw
  let f2 : ℂ → ℂ := fun z ↦ z ^ 2 + z⁻¹
  have hf2_diff : DifferentiableOn ℂ f2 {0}ᶜ := fun z hz ↦
    ((differentiableAt_id.pow 2).add (differentiableAt_inv hz)).differentiableWithinAt
  have hf2_surj : ∀ a : ℂ, ∃ w : ℂ, w ≠ 0 ∧ f2 w = a := by
    intro a
    let P : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C a * Polynomial.X + 1
    have hdeg3 : P.natDegree = 3 := by
      have hdeg_lin : (Polynomial.C a * Polynomial.X - 1).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        exact Polynomial.natDegree_mul_le.trans (by simp)
      have hdeg_eq : P = Polynomial.X ^ 3 - (Polynomial.C a * Polynomial.X - 1) := by
        dsimp [P]; ring
      rw [hdeg_eq, Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · simp
      · rw [Polynomial.natDegree_X_pow]
        omega
    have hpos_deg : 0 < P.degree := by
      rw [Polynomial.degree_eq_natDegree (fun h0 ↦ by simp [h0] at hdeg3), hdeg3]
      norm_num
    obtain ⟨w, hw⟩ := Complex.exists_root hpos_deg
    have hP0 : w ^ 3 - a * w + 1 = 0 := by simpa [P] using hw
    have hw0 : w ≠ 0 := by
      rintro rfl
      norm_num at hP0
    refine ⟨w, hw0, ?_⟩
    dsimp [f2]
    field_simp [hw0]
    linear_combination hP0
  have hf2_no : attainedTotallyRamifiedValuesOnPunctured f2 = ∅ := by
    ext a
    simp only [mem_attainedTotallyRamifiedValuesOnPunctured,
      isAttainedTotallyRamifiedOnPunctured_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨w, hw0, hfw⟩ hd
    have hd_w : deriv f2 w = 2 * w - (w ^ 2)⁻¹ := by
      have hd1 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * w) w := by simpa using hasDerivAt_pow 2 w
      have hd2 : HasDerivAt (fun z : ℂ ↦ z⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw0
      dsimp only [f2]
      rw [(hd1.fun_add hd2).deriv, ← sub_eq_add_neg]
    have hdw0 : 2 * w - (w ^ 2)⁻¹ = 0 := hd_w ▸ hd w hw0 hfw
    have hw3 : 2 * w ^ 3 = 1 := by
      have hmul := congrArg (fun x ↦ x * w ^ 2) hdw0
      simp only [zero_mul, sub_mul] at hmul
      rw [inv_mul_cancel₀ (pow_ne_zero 2 hw0)] at hmul
      linear_combination hmul
    let w' : ℂ := -2 * w
    have hw'0 : w' ≠ 0 := mul_ne_zero (by norm_num) hw0
    have hfw' : f2 w' = a := by
      rw [← hfw]
      dsimp [f2, w']
      have hdiff : (-2 * w) ^ 2 + (-2 * w)⁻¹ - (w ^ 2 + w⁻¹) =
          (6 * w ^ 3 - 3) * (2 * w)⁻¹ := by
        field_simp [hw0]; ring
      have h0 : 6 * w ^ 3 - 3 = 0 := by linear_combination 3 * hw3
      rw [← sub_eq_zero, hdiff, h0, zero_mul]
    have hd_w' : deriv f2 w' = 2 * w' - (w' ^ 2)⁻¹ := by
      have hd1 : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * w') w' := by
        simpa using hasDerivAt_pow 2 w'
      have hd2 : HasDerivAt (fun z : ℂ ↦ z⁻¹) (-(w' ^ 2)⁻¹) w' := hasDerivAt_inv hw'0
      dsimp only [f2]
      rw [(hd1.fun_add hd2).deriv, ← sub_eq_add_neg]
    have hdw'0 := hd w' hw'0 hfw'
    rw [hd_w'] at hdw'0
    have hmul' := congrArg (fun x ↦ x * (4 * w ^ 2)) hdw'0
    simp only [zero_mul] at hmul'
    have hval : (2 * w' - (w' ^ 2)⁻¹) * (4 * w ^ 2) = -9 := by
      have hsq : w' ^ 2 = 4 * w ^ 2 := by dsimp [w']; ring
      rw [hsq, sub_mul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hw0))]
      dsimp [w']
      linear_combination -8 * hw3
    rw [hval] at hmul'
    norm_num at hmul'
  let f3 : ℂ → ℂ := fun z ↦ (z⁻¹ - 1) ^ 2
  have hf3_diff : DifferentiableOn ℂ f3 {0}ᶜ := fun z hz ↦
    (((differentiableAt_inv hz).sub_const 1).pow 2).differentiableWithinAt
  have hf3_nc : ¬ ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → f3 w = c := by
    rintro ⟨c, hc⟩
    have h1 := hc 1 (by norm_num)
    have h2 := hc (2⁻¹) (by norm_num)
    simp only [f3, inv_one, inv_inv] at h1 h2
    norm_num at h1 h2
    exact (by norm_num : (0 : ℂ) ≠ 1) (h1.trans h2.symm)
  have hf3_deriv (w : ℂ) (hw : w ≠ 0) :
      deriv f3 w = 2 * (w⁻¹ - 1) * -(w ^ 2)⁻¹ := by
    have hd_in : HasDerivAt (fun z : ℂ ↦ z⁻¹ - 1) (-(w ^ 2)⁻¹) w :=
      (hasDerivAt_inv hw).sub_const 1
    have hd_sq : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * (w⁻¹ - 1)) (w⁻¹ - 1) := by
      simpa using hasDerivAt_pow 2 (w⁻¹ - 1)
    exact (hd_sq.comp w hd_in).deriv
  have hf3_rv : attainedTotallyRamifiedValuesOnPunctured f3 = {0} := by
    ext a
    rw [mem_attainedTotallyRamifiedValuesOnPunctured, isAttainedTotallyRamifiedOnPunctured_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨w, hw0, hfw⟩, hd⟩
      have hd0 := hd w hw0 hfw
      rw [hf3_deriv w hw0] at hd0
      have hfac1 : (-(w ^ 2)⁻¹ : ℂ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hw0))
      have hw1 : w⁻¹ - 1 = 0 := by
        rcases mul_eq_zero.mp hd0 with h2 | hneg
        · exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
        · exact absurd hneg hfac1
      rw [← hfw]
      simp [f3, hw1]
    · rintro rfl
      refine ⟨⟨1, one_ne_zero, by simp [f3]⟩, fun w hw0 hfw ↦ ?_⟩
      have hw1 : w⁻¹ - 1 = 0 := sq_eq_zero_iff.mp hfw
      rw [hf3_deriv w hw0, hw1, mul_zero, zero_mul]
  have hf3_ram0 : isAttainedTotallyRamifiedOnPunctured f3 0 := by
    rw [← mem_attainedTotallyRamifiedValuesOnPunctured, hf3_rv]
    exact Set.mem_singleton 0
  have hf3_p3_2 := remark_laurent_part3_one_ramified (n := 2) hf3_diff hf3_nc hf3_rv
  have hf3_p3_3 := remark_laurent_part3_one_ramified (n := 3) hf3_diff hf3_nc hf3_rv
  have hf3_ne_3 := remark_laurent_part3_nonempty (by decide : 2 ≤ 3) hf3_diff hf3_ram0
  have hf3_lt3 : exceptionalUnitJordanSet 3 f3 0 ⊂ nonTrivialJordanSet 3 0 := by
    refine ⟨hf3_p3_3.2.1, fun heq ↦ ?_⟩
    have hord3 := hf3_p3_3.2.2.mp (Set.Subset.antisymm hf3_p3_3.2.1 heq) 1 one_ne_zero
      (by simp [f3])
    have hg_an : AnalyticAt ℂ (fun u : ℂ ↦ u⁻¹ - 1) 1 :=
      (analyticAt_id.inv one_ne_zero).sub analyticAt_const
    have hg_d : deriv (fun u : ℂ ↦ u⁻¹ - 1) 1 ≠ 0 := by
      have hd := (hasDerivAt_inv (one_ne_zero : (1 : ℂ) ≠ 0)).sub_const 1
      rw [hd.deriv]
      norm_num
    have hord2 : analyticOrderAt (fun u : ℂ ↦ f3 u - 0) 1 = (2 : ENat) := by
      have hcomp :
          (fun u : ℂ ↦ f3 u - 0) = (fun v : ℂ ↦ (v - 0) ^ 2) ∘ (fun u : ℂ ↦ u⁻¹ - 1) := by
        ext u; simp [f3]
      have hsub1 : (1⁻¹ - 1 : ℂ) = 0 := by norm_num
      rw [hcomp, analyticOrderAt_comp_of_deriv_ne_zero hg_an hg_d, hsub1,
        ValueDistribution.analyticOrderAt_sub_const_pow 0 2]
      rfl
    rw [hord2] at hord3
    norm_num at hord3
  let f4 : ℂ → ℂ := fun z ↦ (z + z⁻¹) / 2
  have hf4_diff : DifferentiableOn ℂ f4 {0}ᶜ := fun z hz ↦
    (((differentiableAt_id).add (differentiableAt_inv hz)).div_const 2).differentiableWithinAt
  have hf4_deriv (w : ℂ) (hw : w ≠ 0) : deriv f4 w = (1 - (w ^ 2)⁻¹) / 2 := by
    have hd : HasDerivAt f4 ((1 + -(w ^ 2)⁻¹) / 2) w :=
      ((hasDerivAt_id w).add (hasDerivAt_inv hw)).div_const 2
    rw [hd.deriv, ← sub_eq_add_neg]
  have hf4_rv : attainedTotallyRamifiedValuesOnPunctured f4 = {1, -1} := by
    ext a
    rw [mem_attainedTotallyRamifiedValuesOnPunctured, isAttainedTotallyRamifiedOnPunctured_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨w, hw0, hfw⟩, hd⟩
      have hd0 := hd w hw0 hfw
      rw [hf4_deriv w hw0] at hd0
      have hw2 : w ^ 2 = 1 := by
        have h1 : (w ^ 2)⁻¹ = 1 := by linear_combination -2 * hd0
        simpa using congrArg Inv.inv h1
      rcases sq_eq_one_iff.mp hw2 with rfl | rfl
      · left; simpa [f4] using hfw.symm
      · right
        have hfn1 : f4 (-1) = -1 := by simp [f4]
        exact hfw.symm.trans hfn1
    · rintro (rfl | rfl)
      · refine ⟨⟨1, one_ne_zero, by simp [f4]⟩, fun w hw0 hfw ↦ ?_⟩
        have hw_sub : (w - 1) ^ 2 = 0 := by
          dsimp [f4] at hfw; field_simp [hw0] at hfw; linear_combination hfw
        have hw1 : w = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hw_sub)
        rw [hf4_deriv w hw0, hw1]; norm_num
      · refine ⟨⟨-1, by norm_num, by simp [f4]⟩, fun w hw0 hfw ↦ ?_⟩
        have hw_add : (w + 1) ^ 2 = 0 := by
          dsimp [f4] at hfw; field_simp [hw0] at hfw; linear_combination hfw
        have hwn1 : w = -1 := eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hw_add)
        rw [hf4_deriv w hw0, hwn1]; norm_num
  have hf4_1n1 : (1 : ℂ) ≠ -1 := by norm_num
  have hf4_p4_2 := remark_laurent_part4_two_ramified (n := 2) hf4_diff hf4_1n1 hf4_rv
  have hf4_d2 := remark_laurent_part4_dim_two hf4_diff hf4_1n1 hf4_rv
  have hf4_p4_3 := remark_laurent_part4_two_ramified (n := 3) hf4_diff hf4_1n1 hf4_rv
  have hf4_g3 := remark_laurent_part4_ge_three (by decide : 3 ≤ 3) hf4_diff hf4_1n1 hf4_rv
  refine ⟨remark_laurent_part1_omits hf1_diff hf1_nc hf1_om,
    remark_laurent_part2_surjective hf2_diff hf2_surj hf2_no,
    ⟨hf3_p3_2.1, remark_laurent_part3_dim_two hf3_diff hf3_nc hf3_rv,
      hf3_p3_3.1, hf3_ne_3, hf3_lt3⟩,
    ⟨hf4_p4_2, hf4_d2.1, hf4_d2.2, hf4_p4_3, hf4_g3.1, hf4_g3.2.1, hf4_g3.2.2.1,
      hf4_g3.2.2.2⟩⟩

end LaurentRemark

end Papers.arxiv_2412_08678
