module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Gothwal, "More on the (uniform)
   Mazur intersection property", arXiv:2404.11970, https://arxiv.org/abs/2404.11970, DOI:
   https://doi.org/10.4064/sm231207-19-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.MazurIntersection.Characterizations
public import PaperLib.Analysis.NormedSpace.MazurIntersection.ModulusConvexity
public import PaperLib.Analysis.NormedSpace.MazurIntersection.Properties
public import PaperLib.Analysis.NormedSpace.MazurIntersection.Slices
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2404_11970.DualDentingModulus
public import Papers.arxiv_2404_11970.HyperplaneUMIP
public import TauCeti.Analysis.Convex.Uniform.Modulus

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Module.Dual.Basic

/-!
# Slice-Distance Modulus of UMIP and Dual Convexity Comparison (`arXiv:2404.11970`, Section 5)

This module formalizes Section 5 (Modulus of the UMIP by Slices) of Deepak Gothwal,
*More on the (Uniform) Mazur Intersection Property* (`arXiv:2404.11970`).

## Main declarations

* `Papers.arxiv_2404_11970.sliceDistModulusAtVec`,
  `Papers.arxiv_2404_11970.sliceDistModulusAt`,
  `Papers.arxiv_2404_11970.sliceDistModulus`: slice-distance moduli $\beta(f, x, t)$,
  $\beta(f, t)$, and $\beta(t)$ with `[0, 1]` bounds (`t ≤ 1`) and monotonicity for `t₁ ≤ t₂ ≤ 2`.
* `Papers.arxiv_2404_11970.weakStarUnitBallSlice_subset_ball_of_sliceDistModulusAtVec_pos`:
  weak-star slice inclusion into dual open balls.
* `Papers.arxiv_2404_11970.isWeakStarSemidentingPoint_iff_forall_sliceDistModulusAt_pos`,
  `Papers.arxiv_2404_11970.hasMazurIntersectionProperty_iff_forall_sliceDistModulusAt_pos`,
  `Papers.arxiv_2404_11970.hasUniformMazurIntersectionProperty_iff_forall_sliceDistModulus_pos`:
  slice-distance modulus characterizations of weak-star semidenting points, MIP, and UMIP.
* `Papers.arxiv_2404_11970.diam_weakStarUnitBallSlice_lt_of_two_mul_modulusOfConvexity` and
  `diam_weakStarUnitBallSlice_lt_of_two_mul_sphereModulusOfConvexity`: uniform convexity slice
  diameter bounds.
* `Papers.arxiv_2404_11970.two_mul_modulusOfConvexity_le_sliceDistModulus` and
  `Papers.arxiv_2404_11970.two_mul_sphereModulusOfConvexity_le_sliceDistModulus`: lower bound
  `2 * δ_{E*}(t) ≤ β(t)` for `t ≤ 1`.
* `Papers.arxiv_2404_11970.euclideanSpace_fin_two_joint_nonvacuity`: joint non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` verifying all main denting, H-UMIP, UMIP, and modulus properties.

## Source correspondence

- `main.tex`, Section 5 (lines 744–751): `sliceDistModulusAtVec`,
  `sliceDistModulusAt`, `sliceDistModulus`.
- `\label{lem6}` (lines 753–758): `weakStarUnitBallSlice_subset_ball_of_sliceDistModulusAtVec_pos`.
- `\label{thm7}` (lines 765–767): `isWeakStarSemidentingPoint_iff_forall_sliceDistModulusAt_pos`,
  `hasMazurIntersectionProperty_iff_forall_sliceDistModulusAt_pos`.
- `\label{thm8}` (lines 778–780):
  `hasUniformMazurIntersectionProperty_iff_forall_sliceDistModulus_pos`.
- `\label{rmk1}` (lines 792–794): `sliceDistModulusAtVec_mono`, `sliceDistModulusAt_mono`,
  `sliceDistModulus_mono`.
- `\label{ob2}` and following remark (lines 800–820):
  `diam_weakStarUnitBallSlice_lt_of_two_mul_modulusOfConvexity`,
  `diam_weakStarUnitBallSlice_lt_of_two_mul_sphereModulusOfConvexity`,
  `two_mul_modulusOfConvexity_le_sliceDistModulus`,
  `two_mul_sphereModulusOfConvexity_le_sliceDistModulus`.

## Formalization Notes

None for Section 5 (under Lean's totalized `Real.sInf ∅ = 0`, `\label{thm8}` and the global lower
bound assume `[Nontrivial E]` so `S(E*)` is nonempty; `sphereModulusOfConvexity` formulations
assume `2 ≤ Module.rank ℝ E`).
-/

public section

noncomputable section

open Metric Set Bornology NormedSpace

namespace Papers.arxiv_2404_11970

/-! ### Definitions of the Slice-Distance Moduli -/

section Definitions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The directional slice-distance modulus `β(f, x, t)`, defined as the infimum of `1 - g x`
over functionals `g : StrongDual ℝ E` with `‖g‖ ≤ 1` and `t ≤ ‖f - g‖`. -/
def sliceDistModulusAtVec (f : StrongDual ℝ E) (x : E) (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ t ≤ ‖f - g‖ ∧ r = 1 - g x}

/-- Definitional unfolding of `sliceDistModulusAtVec`. -/
theorem sliceDistModulusAtVec_def (f : StrongDual ℝ E) (x : E) (t : ℝ) :
    sliceDistModulusAtVec f x t =
      sInf {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ t ≤ ‖f - g‖ ∧ r = 1 - g x} := by
  rfl

/-- The slice-distance modulus `β(f, t)` at a functional `f`, defined as the supremum of
`sliceDistModulusAtVec f x t` over unit vectors `‖x‖ = 1`. -/
def sliceDistModulusAt (f : StrongDual ℝ E) (t : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = sliceDistModulusAtVec f x t}

/-- Definitional unfolding of `sliceDistModulusAt`. -/
theorem sliceDistModulusAt_def (f : StrongDual ℝ E) (t : ℝ) :
    sliceDistModulusAt f t =
      sSup {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = sliceDistModulusAtVec f x t} := by
  rfl

end Definitions

section GlobalDefinition

variable (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The global slice-distance modulus `β(t)` of `E`, defined as the infimum of
`sliceDistModulusAt f t` over unit functionals `‖f‖ = 1`. -/
def sliceDistModulus (t : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = sliceDistModulusAt f t}

/-- Definitional unfolding of `sliceDistModulus`. -/
theorem sliceDistModulus_def (t : ℝ) :
    sliceDistModulus E t =
      sInf {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = sliceDistModulusAt f t} := by
  rfl

end GlobalDefinition

/-! ### Private Helpers, Bounds, and Monotonicity (`rmk1`) -/

section PrivateHelpers

private lemma apply_le_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {g : StrongDual ℝ E} (hg : ‖g‖ ≤ 1) {x : E} (hx : ‖x‖ ≤ 1) : g x ≤ 1 := by
  calc g x ≤ |g x| := le_abs_self _
    _ ≤ ‖g‖ * ‖x‖ := g.le_opNorm x
    _ ≤ 1 * 1 := mul_le_mul hg hx (norm_nonneg x) zero_le_one
    _ = 1 := one_mul 1

private lemma sliceDistModulusAtVec_bddBelow {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : StrongDual ℝ E) {x : E} (hx : ‖x‖ ≤ 1) (t : ℝ) :
    BddBelow {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ t ≤ ‖f - g‖ ∧ r = 1 - g x} :=
  ⟨0, fun _ ⟨_, hg, _, hr⟩ ↦ hr ▸ sub_nonneg.mpr (apply_le_one hg hx)⟩

private lemma one_mem_sliceDistModulusAtVec_set {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) (x : E) {t : ℝ} (ht : t ≤ 1) :
    (1 : ℝ) ∈ {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ t ≤ ‖f - g‖ ∧ r = 1 - g x} :=
  ⟨0, by simp, by simpa [hf] using ht, by simp⟩

private lemma neg_mem_sliceDistModulusAtVec_set {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) (x : E) {t : ℝ} (ht : t ≤ 2) :
    1 + f x ∈ {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ t ≤ ‖f - g‖ ∧ r = 1 - g x} :=
  ⟨-f, by simp [hf], by
    have heq : f - (-f) = (2 : ℝ) • f := by module
    rw [heq, norm_smul, Real.norm_of_nonneg zero_le_two, hf, mul_one]; exact ht,
    by simp [sub_neg_eq_add]⟩

private lemma exists_norm_eq_one_lt_of_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) : ∃ x : E, ‖x‖ = 1 ∧ α < f x := by
  obtain ⟨v, hv⟩ := f.exists_mul_norm_lt_re_apply hα0 (hf ▸ hα1)
  simp only [RCLike.re_to_real] at hv
  have hvne : v ≠ 0 := by rintro rfl; simp only [norm_zero, mul_zero, map_zero] at hv; linarith
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  · rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hvpos]; linarith

private lemma exists_strongDual_norm_eq_one (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] : ∃ f : StrongDual ℝ E, ‖f‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  obtain ⟨f, hf⟩ := unitSupportSet_nonempty hx
  exact ⟨f, (mem_unitSupportSet_iff.mp hf).1⟩

private lemma nontrivial_of_strongDual_norm_eq_one {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : StrongDual ℝ E} (hf : ‖f‖ = 1) : Nontrivial E := by
  rw [nontrivial_iff_exists_ne 0]; by_contra! hzero
  have hf0 : f = 0 := by ext x; simp [hzero x]
  simp [hf0] at hf

end PrivateHelpers

section BoundsAndMono

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp]
theorem sliceDistModulusAtVec_of_subsingleton [Subsingleton E] (f : StrongDual ℝ E) (x : E)
    {t : ℝ} (ht : t ≤ 0) : sliceDistModulusAtVec f x t = 1 := by
  rw [sliceDistModulusAtVec_def]
  have heq : {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ t ≤ ‖f - g‖ ∧ r = 1 - g x} = {1} := by
    ext r; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun ⟨_, _, _, hr⟩ ↦ by simpa [Subsingleton.elim x 0] using hr, ?_⟩
    rintro rfl; exact ⟨0, by simp, ht.trans (norm_nonneg _), by simp⟩
  rw [heq, csInf_singleton]

@[simp]
theorem sliceDistModulusAt_of_subsingleton [Subsingleton E] (f : StrongDual ℝ E) (t : ℝ) :
    sliceDistModulusAt f t = 0 := by
  have heq : {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = sliceDistModulusAtVec f x t} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro x hx; simp [Subsingleton.elim x 0] at hx
  rw [sliceDistModulusAt_def, heq, Real.sSup_empty]

@[simp]
theorem sliceDistModulus_of_subsingleton [Subsingleton E] (t : ℝ) :
    sliceDistModulus E t = 0 := by
  have heq : {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = sliceDistModulusAt f t} = ∅ := by
    ext r; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro f hf; have hf0 : f = 0 := by ext x; simp [Subsingleton.elim x 0]
    simp [hf0] at hf
  rw [sliceDistModulus_def, heq, Real.sInf_empty]

/-- For `‖x‖ ≤ 1`, the directional slice-distance modulus `sliceDistModulusAtVec f x t` is
nonnegative. -/
theorem sliceDistModulusAtVec_nonneg (f : StrongDual ℝ E) {x : E} (hx : ‖x‖ ≤ 1) (t : ℝ) :
    0 ≤ sliceDistModulusAtVec f x t := by
  rw [sliceDistModulusAtVec_def]
  exact Real.sInf_nonneg fun _ ⟨_, hg, _, hr⟩ ↦ hr ▸ sub_nonneg.mpr (apply_le_one hg hx)

/-- For `‖x‖ ≤ 1`, the directional slice-distance modulus `sliceDistModulusAtVec f x t` is at
most `2`. -/
theorem sliceDistModulusAtVec_le_two (f : StrongDual ℝ E) {x : E} (hx : ‖x‖ ≤ 1) (t : ℝ) :
    sliceDistModulusAtVec f x t ≤ 2 := by
  rw [sliceDistModulusAtVec_def]
  set S : Set ℝ := {r : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ ≤ 1 ∧ t ≤ ‖f - g‖ ∧ r = 1 - g x}
  rcases S.eq_empty_or_nonempty with hS | ⟨r, hr⟩
  · rw [hS, Real.sInf_empty]; norm_num
  · refine (csInf_le (sliceDistModulusAtVec_bddBelow f hx t) hr).trans ?_
    rcases hr with ⟨g, hg, -, rfl⟩
    have : (-g) x ≤ 1 := apply_le_one (by simpa using hg) hx
    simp only [neg_apply] at this; linarith

/-- For `‖f‖ = 1`, `‖x‖ = 1`, and `t ≤ 1`, `sliceDistModulusAtVec f x t ≤ 1`. -/
theorem sliceDistModulusAtVec_le_one {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {x : E}
    (hx : ‖x‖ = 1) {t : ℝ} (ht : t ≤ 1) : sliceDistModulusAtVec f x t ≤ 1 := by
  rw [sliceDistModulusAtVec_def]
  exact csInf_le (sliceDistModulusAtVec_bddBelow f hx.le t)
    (one_mem_sliceDistModulusAtVec_set hf x ht)

/-- Monotonicity of `sliceDistModulusAtVec` in `t`: for `‖f‖ = 1`, `‖x‖ = 1`, and
`t₁ ≤ t₂ ≤ 2`, `sliceDistModulusAtVec f x t₁ ≤ sliceDistModulusAtVec f x t₂`. -/
theorem sliceDistModulusAtVec_mono {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {x : E}
    (hx : ‖x‖ = 1) {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 2) :
    sliceDistModulusAtVec f x t₁ ≤ sliceDistModulusAtVec f x t₂ := by
  rw [sliceDistModulusAtVec_def, sliceDistModulusAtVec_def]
  exact csInf_le_csInf (sliceDistModulusAtVec_bddBelow f hx.le t₁)
    ⟨1 + f x, neg_mem_sliceDistModulusAtVec_set hf x ht₂⟩ fun _ ⟨g, hg, hfg, hr⟩ ↦
    ⟨g, hg, ht₁₂.trans hfg, hr⟩

private lemma sliceDistModulusAt_bddAbove (f : StrongDual ℝ E) (t : ℝ) :
    BddAbove {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = sliceDistModulusAtVec f x t} :=
  ⟨2, fun _ ⟨_, hx, hr⟩ ↦ hr ▸ sliceDistModulusAtVec_le_two f hx.le t⟩

/-- The slice-distance modulus `sliceDistModulusAt f t` is always nonnegative. -/
theorem sliceDistModulusAt_nonneg (f : StrongDual ℝ E) (t : ℝ) :
    0 ≤ sliceDistModulusAt f t := by
  rw [sliceDistModulusAt_def]
  exact Real.sSup_nonneg fun _ ⟨_, hx, hr⟩ ↦ hr ▸ sliceDistModulusAtVec_nonneg f hx.le t

/-- For `‖f‖ = 1` and `t ≤ 1`, `sliceDistModulusAt f t ≤ 1`. -/
theorem sliceDistModulusAt_le_one {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {t : ℝ} (ht : t ≤ 1) :
    sliceDistModulusAt f t ≤ 1 := by
  rw [sliceDistModulusAt_def]
  exact Real.sSup_le (fun _ ⟨_, hx, hr⟩ ↦ hr ▸ sliceDistModulusAtVec_le_one hf hx ht) zero_le_one

/-- Monotonicity of `sliceDistModulusAt` in `t`: for `‖f‖ = 1` and `t₁ ≤ t₂ ≤ 2`,
`sliceDistModulusAt f t₁ ≤ sliceDistModulusAt f t₂`. -/
theorem sliceDistModulusAt_mono {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {t₁ t₂ : ℝ}
    (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 2) :
    sliceDistModulusAt f t₁ ≤ sliceDistModulusAt f t₂ := by
  have : Nontrivial E := nontrivial_of_strongDual_norm_eq_one hf
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq E zero_le_one
  rw [sliceDistModulusAt_def, sliceDistModulusAt_def]
  refine csSup_le ⟨sliceDistModulusAtVec f x₀ t₁, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hr⟩ ↦
    hr ▸ (sliceDistModulusAtVec_mono hf hx ht₁₂ ht₂).trans
      (le_csSup (sliceDistModulusAt_bddAbove f t₂) ⟨x, hx, rfl⟩)

private lemma sliceDistModulus_bddBelow (t : ℝ) :
    BddBelow {r : ℝ | ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ r = sliceDistModulusAt f t} :=
  ⟨0, fun _ ⟨f, _, hr⟩ ↦ hr ▸ sliceDistModulusAt_nonneg f t⟩

/-- On a nontrivial real normed space, `sliceDistModulus E t ≤ 1` for all `t ≤ 1`. -/
theorem sliceDistModulus_le_one [Nontrivial E] {t : ℝ} (ht : t ≤ 1) :
    sliceDistModulus E t ≤ 1 := by
  obtain ⟨f, hf⟩ := exists_strongDual_norm_eq_one E
  rw [sliceDistModulus_def]
  exact (csInf_le (sliceDistModulus_bddBelow (E := E) t) ⟨f, hf, rfl⟩).trans
    (sliceDistModulusAt_le_one hf ht)

/-- Monotonicity of `sliceDistModulus E t` in `t`: for `t₁ ≤ t₂ ≤ 2`,
`sliceDistModulus E t₁ ≤ sliceDistModulus E t₂` (in particular for `0 < t₁ < t₂ < 1`). -/
theorem sliceDistModulus_mono {t₁ t₂ : ℝ} (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 2) :
    sliceDistModulus E t₁ ≤ sliceDistModulus E t₂ := by
  by_cases hnt : Nontrivial E
  · obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one E
    rw [sliceDistModulus_def, sliceDistModulus_def]
    refine le_csInf ⟨sliceDistModulusAt f₀ t₂, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, hr⟩ ↦
      hr ▸ (csInf_le (sliceDistModulus_bddBelow (E := E) t₁) ⟨f, hf, rfl⟩).trans
        (sliceDistModulusAt_mono hf ht₁₂ ht₂)
  · rw [not_nontrivial_iff_subsingleton] at hnt; simp [sliceDistModulus_of_subsingleton]

end BoundsAndMono

section GlobalNonneg

/-- The global slice-distance modulus `sliceDistModulus E t` is always nonnegative. -/
theorem sliceDistModulus_nonneg (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) :
    0 ≤ sliceDistModulus E t := by
  rw [sliceDistModulus_def]
  exact Real.sInf_nonneg fun _ ⟨f, _, hr⟩ ↦ hr ▸ sliceDistModulusAt_nonneg f t

end GlobalNonneg

/-! ### Weak-Star Slice Inclusion and MIP/UMIP Characterizations -/

section Characterizations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Weak-star slice containment.** If `0 < sliceDistModulusAtVec f x t`, then
`weakStarUnitBallSlice E x (1 - sliceDistModulusAtVec f x t) ⊆ ball f t`. -/
theorem weakStarUnitBallSlice_subset_ball_of_sliceDistModulusAtVec_pos
    {f : StrongDual ℝ E} {x : E} {t : ℝ} (hβ : 0 < sliceDistModulusAtVec f x t) :
    weakStarUnitBallSlice E x (1 - sliceDistModulusAtVec f x t) ⊆ ball f t := by
  intro g hg
  rw [mem_weakStarUnitBallSlice_iff] at hg
  rw [mem_ball, dist_eq_norm, norm_sub_rev]
  by_contra! hge
  have hbdd :
      BddBelow {r : ℝ | ∃ g' : StrongDual ℝ E, ‖g'‖ ≤ 1 ∧ t ≤ ‖f - g'‖ ∧ r = 1 - g' x} := by
    by_contra hnot
    rw [sliceDistModulusAtVec_def, Real.sInf_of_not_bddBelow hnot] at hβ; exact lt_irrefl 0 hβ
  have hle := csInf_le hbdd ⟨g, hg.1, hge, rfl⟩
  rw [← sliceDistModulusAtVec_def] at hle; linarith [hg.2]

private lemma one_sub_le_sliceDistModulusAt_of_subset {f : StrongDual ℝ E} (hf : ‖f‖ = 1)
    {x : E} (hx1 : ‖x‖ = 1) {α t : ℝ} (ht1 : t ≤ 1)
    (hslice : weakStarUnitBallSlice E x α ⊆ ball f t) : 1 - α ≤ sliceDistModulusAt f t := by
  have hle : 1 - α ≤ sliceDistModulusAtVec f x t := by
    rw [sliceDistModulusAtVec_def]
    refine le_csInf ⟨1, one_mem_sliceDistModulusAtVec_set hf x ht1⟩ ?_
    rintro _ ⟨g, hg, _, rfl⟩
    by_contra! hlt
    have hg_ball := hslice (mem_weakStarUnitBallSlice_iff.mpr ⟨hg, by linarith⟩)
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hg_ball; linarith
  refine hle.trans ?_
  rw [sliceDistModulusAt_def]
  exact le_csSup (sliceDistModulusAt_bddAbove f t) ⟨x, hx1, rfl⟩

private lemma exists_slice_subset_ball_of_lt_sliceDistModulusAt {f : StrongDual ℝ E} (hf : ‖f‖ = 1)
    {t c : ℝ} (hc0 : 0 < c) (hclt : c < sliceDistModulusAt f t) :
    ∃ x : E, ‖x‖ = 1 ∧ weakStarUnitBallSlice E x (1 - c) ⊆ ball f t := by
  have : Nontrivial E := nontrivial_of_strongDual_norm_eq_one hf
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq E zero_le_one
  rw [sliceDistModulusAt_def] at hclt
  have hne : {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = sliceDistModulusAtVec f x t}.Nonempty :=
    ⟨sliceDistModulusAtVec f x₀ t, x₀, hx₀, rfl⟩
  obtain ⟨_, ⟨x, hx1, rfl⟩, hx_gt⟩ := exists_lt_of_lt_csSup hne hclt
  refine ⟨x, hx1, (weakStarUnitBallSlice_mono x (by linarith :
    1 - sliceDistModulusAtVec f x t ≤ 1 - c)).trans
    (weakStarUnitBallSlice_subset_ball_of_sliceDistModulusAtVec_pos (hc0.trans hx_gt))⟩

/-- A unit functional `f ∈ S(E*)` is a weak-star semidenting point of `B(E*)` if and only if
`0 < sliceDistModulusAt f t` for every `0 < t < 1`. -/
theorem isWeakStarSemidentingPoint_iff_forall_sliceDistModulusAt_pos
    {f : StrongDual ℝ E} (hf : ‖f‖ = 1) :
    IsWeakStarSemidentingPoint f ↔ ∀ t : ℝ, 0 < t → t < 1 → 0 < sliceDistModulusAt f t := by
  constructor
  · intro hsemi t ht0 ht1; rw [isWeakStarSemidentingPoint_def] at hsemi
    obtain ⟨x, α, hx1, _, hα1, hslice⟩ := hsemi.2 t ht0
    exact (sub_pos.mpr hα1).trans_le
      (one_sub_le_sliceDistModulusAt_of_subset hf hx1 ht1.le hslice)
  · intro hpos; rw [isWeakStarSemidentingPoint_def]; refine ⟨hf, fun ε hε ↦ ?_⟩
    set t : ℝ := min ε (1 / 2)
    have ht0 : 0 < t := lt_min hε (by norm_num)
    have ht1 : t < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
    have hsat := hpos t ht0 ht1
    have hsat_le : sliceDistModulusAt f t ≤ 1 := sliceDistModulusAt_le_one hf ht1.le
    obtain ⟨x, hx1, hslice⟩ := exists_slice_subset_ball_of_lt_sliceDistModulusAt hf
      (half_pos hsat) (half_lt_self hsat)
    exact ⟨x, 1 - sliceDistModulusAt f t / 2, hx1, by linarith, by linarith,
      hslice.trans (ball_subset_ball (min_le_left ε (1 / 2)))⟩

/-- **Slice-distance modulus characterization of MIP.** A real normed space `E` has the Mazur
intersection property if and only if `0 < sliceDistModulusAt f t` for every `f ∈ S(E*)` and every
`0 < t < 1`. -/
theorem hasMazurIntersectionProperty_iff_forall_sliceDistModulusAt_pos :
    HasMazurIntersectionProperty E ↔
      ∀ f : StrongDual ℝ E, ‖f‖ = 1 → ∀ t : ℝ, 0 < t → t < 1 → 0 < sliceDistModulusAt f t := by
  rw [hasMazurIntersectionProperty_iff_weakStarSemidenting]
  exact forall₂_congr fun _ hf ↦ isWeakStarSemidentingPoint_iff_forall_sliceDistModulusAt_pos hf

/-- **Slice-distance modulus characterization of UMIP.** A nontrivial real normed space `E` has the
uniform Mazur intersection property if and only if `0 < sliceDistModulus E t` for every
`0 < t < 1`. -/
theorem hasUniformMazurIntersectionProperty_iff_forall_sliceDistModulus_pos [Nontrivial E] :
    HasUniformMazurIntersectionProperty E ↔
      ∀ t : ℝ, 0 < t → t < 1 → 0 < sliceDistModulus E t := by
  rw [hasUniformMazurIntersectionProperty_iff_uniformlyWeakStarSemidenting,
    isUniformlyWeakStarSemidenting_def]
  constructor
  · intro hsemi t ht0 ht1; obtain ⟨α, _, hα1, hsem⟩ := hsemi t ht0
    obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one E; rw [sliceDistModulus_def]
    refine lt_of_lt_of_le (sub_pos.mpr hα1)
      (le_csInf ⟨sliceDistModulusAt f₀ t, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, hr⟩ ↦ ?_)
    obtain ⟨x, hx1, hslice⟩ := hsem f hf
    exact hr ▸ one_sub_le_sliceDistModulusAt_of_subset hf hx1 ht1.le hslice
  · intro hpos ε hε; set t : ℝ := min ε (1 / 2)
    have ht0 : 0 < t := lt_min hε (by norm_num)
    have ht1 : t < 1 := (min_le_right ε (1 / 2)).trans_lt (by norm_num)
    have hβ_pos := hpos t ht0 ht1
    have hβ_le1 := sliceDistModulus_le_one (E := E) ht1.le
    refine ⟨1 - sliceDistModulus E t / 2, by linarith, by linarith, fun f hf ↦ ?_⟩
    have hle_at : sliceDistModulus E t ≤ sliceDistModulusAt f t := by
      rw [sliceDistModulus_def]
      exact csInf_le (sliceDistModulus_bddBelow (E := E) t) ⟨f, hf, rfl⟩
    have hlt_at : sliceDistModulus E t / 2 < sliceDistModulusAt f t := by linarith
    obtain ⟨x, hx1, hslice⟩ :=
      exists_slice_subset_ball_of_lt_sliceDistModulusAt hf (half_pos hβ_pos) hlt_at
    exact ⟨x, hx1, hslice.trans (ball_subset_ball (min_le_left ε (1 / 2)))⟩

end Characterizations

/-! ### Uniform Convexity Diameter Estimate and Modulus Lower Bound -/

section UniformConvexBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Dual uniform convexity slice diameter bound.** If `StrongDual ℝ E` is uniformly convex,
`‖x‖ = 1`, `f ∈ unitSupportSet E x`, and `t > 0`, then the weak-star slice at threshold
`1 - 2 * TauCeti.modulusOfConvexity (StrongDual ℝ E) (t / 2)` has diameter strictly less than
`t`. -/
theorem diam_weakStarUnitBallSlice_lt_of_two_mul_modulusOfConvexity
    (huc : UniformConvexSpace (StrongDual ℝ E)) {x : E} {f : StrongDual ℝ E} (hx : ‖x‖ = 1)
    (hf : f ∈ unitSupportSet E x) {t : ℝ} (ht : 0 < t) :
    diam (weakStarUnitBallSlice E x
      (1 - 2 * TauCeti.modulusOfConvexity (StrongDual ℝ E) (t / 2))) < t :=
  diam_weakStarUnitBallSlice_lt_of_modulusOfConvexity huc hx hf ht

/-- On a real normed space `E` of dimension at least `2` whose dual `StrongDual ℝ E` is uniformly
convex, if `‖x‖ = 1`, `f ∈ unitSupportSet E x`, and `t > 0`, then the weak-star slice at threshold
`1 - 2 * sphereModulusOfConvexity (StrongDual ℝ E) (t / 2)` has diameter strictly less than `t`. -/
theorem diam_weakStarUnitBallSlice_lt_of_two_mul_sphereModulusOfConvexity
    (huc : UniformConvexSpace (StrongDual ℝ E)) (hrank : 2 ≤ Module.rank ℝ E)
    {x : E} {f : StrongDual ℝ E} (hx : ‖x‖ = 1)
    (hf : f ∈ unitSupportSet E x) {t : ℝ} (ht : 0 < t) :
    diam (weakStarUnitBallSlice E x
      (1 - 2 * sphereModulusOfConvexity (StrongDual ℝ E) (t / 2))) < t := by
  rw [sphereModulusOfConvexity_eq_modulusOfConvexity (two_le_rank_strongDual_of_two_le_rank hrank)]
  exact diam_weakStarUnitBallSlice_lt_of_modulusOfConvexity huc hx hf ht

/-- **Slice-distance modulus vs. dual modulus of convexity.** In any nontrivial real normed space
`E`, `2 * TauCeti.modulusOfConvexity (StrongDual ℝ E) t ≤ sliceDistModulus E t` for all `t ≤ 1`. -/
theorem two_mul_modulusOfConvexity_le_sliceDistModulus [Nontrivial E] {t : ℝ} (ht : t ≤ 1) :
    2 * TauCeti.modulusOfConvexity (StrongDual ℝ E) t ≤ sliceDistModulus E t := by
  obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one E; rw [sliceDistModulus_def]
  refine le_csInf ⟨sliceDistModulusAt f₀ t, f₀, hf₀, rfl⟩ fun _ ⟨f, hf, hr⟩ ↦ hr ▸ ?_
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set η₁ : ℝ := min η (1 / 2)
  have hη₁_le : η₁ ≤ η := min_le_left η (1 / 2)
  have hη₁_half : η₁ ≤ 1 / 2 := min_le_right η (1 / 2)
  have hη₁_pos : 0 < η₁ := lt_min hη (by norm_num)
  obtain ⟨x, hx1, _⟩ :=
    exists_norm_eq_one_lt_of_lt_one hf (by linarith) (by linarith : 1 - η₁ < 1)
  have hvec : 2 * TauCeti.modulusOfConvexity (StrongDual ℝ E) t - η ≤
      sliceDistModulusAtVec f x t := by
    rw [sliceDistModulusAtVec_def]
    refine le_csInf ⟨1, one_mem_sliceDistModulusAtVec_set hf x ht⟩ ?_
    rintro _ ⟨g, hg, hfg, rfl⟩
    have hmod := TauCeti.modulusOfConvexity_le (StrongDual ℝ E) hf.le hg hfg
    have hnorm_add : f x + g x ≤ ‖f + g‖ :=
      (le_abs_self _).trans (((f + g).le_opNorm x).trans_eq (by rw [hx1, mul_one]))
    linarith
  have hsup : sliceDistModulusAtVec f x t ≤ sliceDistModulusAt f t := by
    rw [sliceDistModulusAt_def]; exact le_csSup (sliceDistModulusAt_bddAbove f t) ⟨x, hx1, rfl⟩
  linarith

/-- On a real normed space `E` of dimension at least `2`, twice the dual unit-sphere modulus of
convexity `2 * sphereModulusOfConvexity (StrongDual ℝ E) t` is bounded above by
`sliceDistModulus E t` for all `t ≤ 1`. -/
theorem two_mul_sphereModulusOfConvexity_le_sliceDistModulus (hrank : 2 ≤ Module.rank ℝ E)
    {t : ℝ} (ht : t ≤ 1) :
    2 * sphereModulusOfConvexity (StrongDual ℝ E) t ≤ sliceDistModulus E t := by
  have : Nontrivial E := by
    rw [nontrivial_iff_exists_ne 0]
    by_contra! hsub
    have hss : Subsingleton E := ⟨fun a b ↦ by rw [hsub a, hsub b]⟩
    have h0 : Module.rank ℝ E = 0 := by let _ := hss; exact rank_subsingleton' ℝ E
    rw [h0] at hrank; norm_num at hrank
  rw [sphereModulusOfConvexity_eq_modulusOfConvexity (two_le_rank_strongDual_of_two_le_rank hrank)]
  exact two_mul_modulusOfConvexity_le_sliceDistModulus ht

end UniformConvexBound

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section NonVacuity

private lemma uniformConvexSpace_strongDual_of_innerProduct
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    UniformConvexSpace (StrongDual ℝ E) := by
  let e := (InnerProductSpace.toDual ℝ E).symm
  refine ⟨fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, huc⟩ := UniformConvexSpace.uniform_convex (E := E) hε
  refine ⟨δ, hδ, fun f hf g hg hfg ↦ ?_⟩
  have he_add : e (f + g) = e f + e g := e.map_add f g
  have he_sub : e (f - g) = e f - e g := map_sub e f g
  rw [← e.norm_map (f + g), he_add]
  exact huc (by simpa [e.norm_map] using hf) (by simpa [e.norm_map] using hg)
    (by rwa [← e.norm_map (f - g), he_sub] at hfg)

/-- **Joint intended-domain non-vacuity witness.** On the genuine two-dimensional Hilbert space
`EuclideanSpace ℝ (Fin 2)`, `2 ≤ Module.rank ℝ E`, `StrongDual ℝ E` is uniformly convex,
H-UMIP, uniform weak-star denting, and UMIP all hold, and all global moduli `d*(t)`, `d₀*(t)`, and
`β(t)` are strictly positive on their domains. -/
theorem euclideanSpace_fin_two_joint_nonvacuity :
    let E := EuclideanSpace ℝ (Fin 2)
    2 ≤ Module.rank ℝ E ∧
    UniformConvexSpace (StrongDual ℝ E) ∧
    HasHyperplaneUniformMazurIntersectionProperty E ∧
    IsUniformlyWeakStarDenting E ∧
    HasUniformMazurIntersectionProperty E ∧
    (∀ t : ℝ, 0 < t → t < 2 → 0 < dualDentingModulus E t) ∧
    (∀ t : ℝ, 0 < t → t < 2 → 0 < semidentingModulus E t) ∧
    (∀ t : ℝ, 0 < t → t < 1 → 0 < sliceDistModulus E t) := by
  have hrank : 2 ≤ Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have : UniformConvexSpace (StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) :=
    uniformConvexSpace_strongDual_of_innerProduct (EuclideanSpace ℝ (Fin 2))
  have hHUMIP : HasHyperplaneUniformMazurIntersectionProperty (EuclideanSpace ℝ (Fin 2)) :=
    hasHyperplaneUniformMazurIntersectionProperty_iff_uniformConvexSpace_strongDual.mpr
      inferInstance
  have hdent : IsUniformlyWeakStarDenting (EuclideanSpace ℝ (Fin 2)) :=
    (isUniformlyWeakStarDenting_iff_uniformConvexSpace_strongDual hrank).mpr inferInstance
  have hUMIP : HasUniformMazurIntersectionProperty (EuclideanSpace ℝ (Fin 2)) :=
    hHUMIP.hasUniformMazurIntersectionProperty
  refine ⟨hrank, inferInstance, hHUMIP, hdent, hUMIP,
    (by rw [← isUniformlyWeakStarDenting_def]; exact hdent),
    (hasUniformMazurIntersectionProperty_iff_forall_semidentingModulus_pos hrank).mp hUMIP,
    (hasUniformMazurIntersectionProperty_iff_forall_sliceDistModulus_pos).mp hUMIP⟩

end NonVacuity

end Papers.arxiv_2404_11970

end
