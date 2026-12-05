module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meijia Yang, Yong Xia, "Closing the duality
   gap of the generalized trace ratio problem", arXiv:2411.09187,
   https://arxiv.org/abs/2411.09187. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Basic

import PaperLib.Optimization.IntegerProgramming.Farkas
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Convex and Nonhomogeneous Farkas Lemmas

This module formalizes the convex Farkas alternative under generalized Slater's condition and the
nonhomogeneous linear Farkas alternative (with constraint feasibility) from Meijia Yang and Yong
Xia, *Closing the duality gap of the generalized trace ratio problem* (`arXiv:2411.09187`), together
with an explicit counterexample showing that the un-repaired nonhomogeneous Farkas statement without
constraint feasibility fails when the primal linear inequality system is inconsistent.

## Main declarations

- `Papers.arxiv_2411_09187.IsAffineFun`, `Papers.arxiv_2411_09187.isAffineFun_def`,
  `Papers.arxiv_2411_09187.isAffineFun_iff`: predicate characterizing affine real-valued
  functions `x ↦ ℓ x + c`.
- `Papers.arxiv_2411_09187.convex_farkas_lemma`: convex Farkas alternative on a finite-dimensional
  real inner product space under generalized Slater's condition separating affine and nonlinear
  constraints.
- `Papers.arxiv_2411_09187.nonhomog_farkas_repaired`: nonhomogeneous linear Farkas alternative
  under primal linear inequality feasibility `∃ y₀, 0 ≤ y₀ ∧ Aᵀ *ᵥ y₀ ≤ c`.
- `Papers.arxiv_2411_09187.nonhomog_farkas_counterexample`,
  `Papers.arxiv_2411_09187.not_nonhomog_farkas_unrepaired`: explicit `2 × 2` counterexample
  demonstrating that constraint feasibility cannot be omitted from the nonhomogeneous Farkas
  alternative.

## Source correspondence

- Section 2, `\label{Flem}` (Convex Farkas lemma):
  `Papers.arxiv_2411_09187.convex_farkas_lemma`.
- Section 2, `\label{lemmaFarkas}` (Nonhomogeneous Farkas Lemma, repaired with constraint
  feasibility): `Papers.arxiv_2411_09187.nonhomog_farkas_repaired`.
- Section 2, `\label{lemmaFarkas}` (Counterexample to un-repaired statement):
  `Papers.arxiv_2411_09187.nonhomog_farkas_counterexample`,
  `Papers.arxiv_2411_09187.not_nonhomog_farkas_unrepaired`.

## Formalization notes

In Section 2 (`\label{lemmaFarkas}`), the nonhomogeneous Farkas alternative is stated without a
feasibility hypothesis on `Aᵀ *ᵥ y ≤ c, 0 ≤ y` and proved by invoking `\label{Flem}` on `Ω = ℝ^p`
without verifying Slater's condition for `g_{p+1}(y) = Aᵀ y - c ≤ 0` and `g_i(y) = -y_i ≤ 0`.
When `{y ≥ 0 | Aᵀ *ᵥ y ≤ c}` is empty, `(i)` holds vacuously while `(ii)` can fail (for example,
`A = [[1, -1], [-1, 1]]`, `b = [-1, -1]`, `c = [-1, -1]`). Adding `∃ y₀, 0 ≤ y₀ ∧ Aᵀ *ᵥ y₀ ≤ c`
restores Slater's condition and makes the equivalence valid.
-/

@[expose] public section

namespace Papers.arxiv_2411_09187

open Set
open scoped BigOperators Matrix Topology

/-! ### Affine real-valued functions -/

/-- A real-valued function `h : E → ℝ` is affine if it is the sum of a linear functional and a
constant. -/
def IsAffineFun {E : Type*} [AddCommGroup E] [Module ℝ E] (h : E → ℝ) : Prop :=
  ∃ (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, h x = ℓ x + c

/-- Definitional equality for `IsAffineFun`. -/
lemma isAffineFun_def {E : Type*} [AddCommGroup E] [Module ℝ E] (h : E → ℝ) :
    IsAffineFun h = (∃ (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, h x = ℓ x + c) := rfl

/-- Characterization of `IsAffineFun`. -/
@[simp, grind =]
lemma isAffineFun_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (h : E → ℝ) :
    IsAffineFun h ↔ ∃ (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, h x = ℓ x + c := .rfl

private lemma convex_setOf_eq_zero_of_isAffineFun {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} (hh : IsAffineFun h) : Convex ℝ {x : E | h x = 0} := by
  obtain ⟨ℓ, c, hh⟩ := hh
  intro x hx y hy a b _ _ hab
  simp only [mem_ofPred_eq, hh] at hx hy ⊢
  calc
    ℓ (a • x + b • y) + c = a * (ℓ x + c) + b * (ℓ y + c) + (1 - (a + b)) * c := by
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    _ = 0 := by rw [hx, hy, hab]; ring

private lemma add_convex_combo {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ v₁ v₂ : E) {a b : ℝ} (hab : a + b = 1) :
    x₀ + (a • v₁ + b • v₂) = a • (x₀ + v₁) + b • (x₀ + v₂) := by
  calc
    x₀ + (a • v₁ + b • v₂) = (a + b) • x₀ + (a • v₁ + b • v₂) := by rw [hab, one_smul]
    _ = a • (x₀ + v₁) + b • (x₀ + v₂) := by module

/-! ### Convex Farkas lemma under generalized Slater's condition -/

section ConvexFarkas

private lemma exists_strict_slater_point {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} {Ω : Set E} (hΩ : Convex ℝ Ω)
    {g : Fin m → E → ℝ} (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hslater : ∃ x₀ ∈ intrinsicInterior ℝ Ω,
      ∀ i, (IsAffineFun (g i) → g i x₀ ≤ 0) ∧ (¬ IsAffineFun (g i) → g i x₀ < 0)) :
    let P_aff : Set E := {x : E | ∀ i, IsAffineFun (g i) → g i x ≤ 0}
    let isEqIdx : Fin m → Prop := fun i ↦ IsAffineFun (g i) ∧ ∀ x ∈ Ω ∩ P_aff, g i x = 0
    ∃ x_ε ∈ intrinsicInterior ℝ Ω,
      x_ε ∈ P_aff ∧ (∀ i, isEqIdx i → g i x_ε = 0) ∧ (∀ i, ¬ isEqIdx i → g i x_ε < 0) := by
  classical
  intro P_aff isEqIdx
  obtain ⟨x₀, hx₀_int, hx₀_slater⟩ := hslater
  have hx₀_Ω : x₀ ∈ Ω := intrinsicInterior_subset hx₀_int
  have hx₀_P : x₀ ∈ P_aff := fun i hi ↦ (hx₀_slater i).1 hi
  have hP_conv : Convex ℝ P_aff := by
    intro x hx y hy a b ha hb hab i hi
    calc
      g i (a • x + b • y) ≤ a * g i x + b * g i y := (hg i).2 trivial trivial ha hb hab
      _ ≤ a * 0 + b * 0 := by
        gcongr
        · exact hx i hi
        · exact hy i hi
      _ = 0 := by ring
  have hΩP_conv : Convex ℝ (Ω ∩ P_aff) := hΩ.inter hP_conv
  let I_lt : Finset (Fin m) := Finset.univ.filter (fun i ↦ IsAffineFun (g i) ∧ ¬ isEqIdx i)
  let I_nl : Finset (Fin m) := Finset.univ.filter (fun i ↦ ¬ IsAffineFun (g i))
  have hx_mid_exists :
      ∃ x_mid ∈ Ω ∩ P_aff, ∀ i ∈ I_lt, g i x_mid < 0 := by
    by_cases hI_lt : I_lt.Nonempty
    · have hw_ex : ∀ i : I_lt, ∃ w ∈ Ω ∩ P_aff, g i.1 w < 0 := by
        intro ⟨i, hi⟩
        rw [Finset.mem_filter] at hi
        obtain ⟨hi_aff, hi_not_eq⟩ := hi.2
        have hnot : ¬ ∀ x ∈ Ω ∩ P_aff, g i x = 0 := fun h ↦ hi_not_eq ⟨hi_aff, h⟩
        push Not at hnot
        obtain ⟨w, hw, hne⟩ := hnot
        exact ⟨w, hw, lt_of_le_of_ne (hw.2 i hi_aff) hne⟩
      choose w hw_mem hw_lt using hw_ex
      let k : ℝ := (I_lt.card : ℝ)
      have hk_pos : 0 < k := Nat.cast_pos.mpr hI_lt.card_pos
      let x_mid : E := ∑ i ∈ I_lt.attach, (1 / k) • w i
      refine ⟨x_mid, ?_, ?_⟩
      · refine hΩP_conv.sum_mem (fun _ _ ↦ by positivity) ?_ (fun i _ ↦ hw_mem i)
        rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one_div_cancel hk_pos.ne']
      · intro i hi
        have hle : g i x_mid ≤ ∑ j ∈ I_lt.attach, (1 / k) * g i (w j) := by
          refine (hg i).map_sum_le (fun _ _ ↦ by positivity) ?_ (fun _ _ ↦ trivial)
          rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, mul_one_div_cancel hk_pos.ne']
        have hi_att : (⟨i, hi⟩ : I_lt) ∈ I_lt.attach := Finset.mem_attach I_lt ⟨i, hi⟩
        rw [← Finset.add_sum_erase _ _ hi_att] at hle
        have hi_aff : IsAffineFun (g i) := (Finset.mem_filter.mp hi).2.1
        have hterm1 : (1 / k) * g i (w ⟨i, hi⟩) < 0 :=
          mul_neg_of_pos_of_neg (by positivity) (hw_lt ⟨i, hi⟩)
        have hterm2 : ∑ j ∈ I_lt.attach.erase ⟨i, hi⟩, (1 / k) * g i (w j) ≤ 0 := by
          refine Finset.sum_nonpos fun j _ ↦ ?_
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ((hw_mem j).2 i hi_aff)
        linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hI_lt
      exact ⟨x₀, ⟨hx₀_Ω, hx₀_P⟩, fun i hi ↦ by simp [hI_lt] at hi⟩
  obtain ⟨x_mid, hx_mid_ΩP, hx_mid_lt⟩ := hx_mid_exists
  have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ i ∈ I_nl, (1 - ε) * g i x₀ + ε * g i x_mid < 0 := by
    by_cases hI_nl : I_nl.Nonempty
    · let δ : ℝ := I_nl.inf' hI_nl (fun i ↦ -g i x₀)
      have hδ_pos : 0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        rw [Finset.mem_filter] at hi
        exact neg_pos.mpr ((hx₀_slater i).2 hi.2)
      let M : ℝ := 1 + ∑ i ∈ I_nl, |g i x_mid - g i x₀|
      have hM_pos : 0 < M := by
        have hsum_nonneg : 0 ≤ ∑ i ∈ I_nl, |g i x_mid - g i x₀| :=
          Finset.sum_nonneg fun i _ ↦ abs_nonneg _
        linarith
      let ε : ℝ := min (1 / 2 : ℝ) ((δ / 2) / M)
      have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (half_pos hδ_pos) hM_pos)
      have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨ε, hε_pos, hε_lt_one, fun i hi ↦ ?_⟩
      have hδ_le : δ ≤ -g i x₀ := Finset.inf'_le (fun j ↦ -g j x₀) hi
      have habs_le : |g i x_mid - g i x₀| ≤ M := by
        have hle_sum : |g i x_mid - g i x₀| ≤ ∑ j ∈ I_nl, |g j x_mid - g j x₀| :=
          Finset.single_le_sum (f := fun j ↦ |g j x_mid - g j x₀|)
            (fun _ _ ↦ abs_nonneg _) hi
        linarith
      have hε_le : ε ≤ (δ / 2) / M := min_le_right _ _
      have h1 : ε * (g i x_mid - g i x₀) ≤ ε * |g i x_mid - g i x₀| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
      have h2 : ε * |g i x_mid - g i x₀| ≤ ((δ / 2) / M) * M :=
        mul_le_mul hε_le habs_le (abs_nonneg _) (by positivity)
      have h3 : ((δ / 2) / M) * M = δ / 2 := div_mul_cancel₀ (δ / 2) hM_pos.ne'
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hI_nl
      exact ⟨1 / 2, by norm_num, by norm_num, fun i hi ↦ by simp [hI_nl] at hi⟩
  obtain ⟨ε, hε_pos, hε_lt_one, hε_nl⟩ := hε_exists
  let x_ε : E := (1 - ε) • x₀ + ε • x_mid
  have hx_ε_int : x_ε ∈ intrinsicInterior ℝ Ω := by
    refine hΩ.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hx₀_int (subset_intrinsicClosure hx_mid_ΩP.1) ?_
    exact ⟨1 - ε, ε, sub_pos.mpr hε_lt_one, hε_pos, sub_add_cancel 1 ε, rfl⟩
  have hx_ε_ΩP : x_ε ∈ Ω ∩ P_aff :=
    hΩP_conv ⟨hx₀_Ω, hx₀_P⟩ hx_mid_ΩP (sub_nonneg.mpr hε_lt_one.le) hε_pos.le
      (sub_add_cancel 1 ε)
  refine ⟨x_ε, hx_ε_int, hx_ε_ΩP.2, fun i hi ↦ hi.2 x_ε hx_ε_ΩP, fun i hi ↦ ?_⟩
  by_cases hi_aff : IsAffineFun (g i)
  · have hi_lt : i ∈ I_lt := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_aff, hi⟩
    have hconv : g i x_ε ≤ (1 - ε) * g i x₀ + ε * g i x_mid :=
      (hg i).2 trivial trivial (sub_nonneg.mpr hε_lt_one.le) hε_pos.le (sub_add_cancel 1 ε)
    have hterm1 : (1 - ε) * g i x₀ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hε_lt_one.le) (hx₀_P i hi_aff)
    have hterm2 : ε * g i x_mid < 0 := mul_neg_of_pos_of_neg hε_pos (hx_mid_lt i hi_lt)
    linarith
  · have hi_nl : i ∈ I_nl := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_aff⟩
    have hconv : g i x_ε ≤ (1 - ε) * g i x₀ + ε * g i x_mid :=
      (hg i).2 trivial trivial (sub_nonneg.mpr hε_lt_one.le) hε_pos.le (sub_add_cancel 1 ε)
    linarith [hε_nl i hi_nl]

private lemma exists_nonneg_multipliers_off_eq {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] {Ω H : Set E} (hΩ : Convex ℝ Ω) (hH : Convex ℝ H)
    {x_ε : E} (hx_ε : x_ε ∈ Ω ∩ H) {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {g' : ι → E → ℝ} (hg' : ∀ i, ConvexOn ℝ Set.univ (g' i)) (hx_ε_lt : ∀ i, g' i x_ε < 0)
    (hno' : ¬ ∃ x ∈ Ω ∩ H, f x < 0 ∧ ∀ i, g' i x ≤ 0) :
    ∃ lam' : ι → ℝ, (∀ i, 0 ≤ lam' i) ∧ ∀ x ∈ Ω ∩ H, 0 ≤ f x + ∑ i, lam' i * g' i x := by
  classical
  let C : Set (ℝ × (ι → ℝ)) :=
    {p | ∃ x ∈ Ω ∩ H, f x < p.1 ∧ ∀ i, g' i x < p.2 i}
  have hC_open : IsOpen C := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨r₀, u₀⟩ ⟨x, hx, hfx, hgx⟩
    have heq_pi :
        {u : ι → ℝ | ∀ i, g' i x < u i} = ⋂ i : ι, (fun u : ι → ℝ ↦ u i) ⁻¹' Ioi (g' i x) := by
      ext u
      simp
    refine ⟨Ioi (f x) ×ˢ {u : ι → ℝ | ∀ i, g' i x < u i}, ?_, ?_, ?_⟩
    · rintro ⟨r, u⟩ ⟨hr, hu⟩
      exact ⟨x, hx, hr, hu⟩
    · rw [heq_pi]
      refine isOpen_Ioi.prod (isOpen_iInter_of_finite fun i ↦ ?_)
      exact isOpen_Ioi.preimage (continuous_apply i)
    · exact ⟨hfx, hgx⟩
  have hC_conv : Convex ℝ C := by
    rintro ⟨r₁, u₁⟩ ⟨x₁, hx₁, hfx₁, hgx₁⟩ ⟨r₂, u₂⟩ ⟨x₂, hx₂, hfx₂, hgx₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, (hΩ.inter hH) hx₁ hx₂ ha hb hab, ?_, ?_⟩
    · change f (a • x₁ + b • x₂) < a * r₁ + b * r₂
      have hfle : f (a • x₁ + b • x₂) ≤ a * f x₁ + b * f x₂ :=
        hf.2 trivial trivial ha hb hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simp only [zero_mul, one_mul, zero_add] at hfle ⊢
        exact hfle.trans_lt hfx₂
      · have h1 : a * f x₁ < a * r₁ := mul_lt_mul_of_pos_left hfx₁ ha_pos
        have h2 : b * f x₂ ≤ b * r₂ := mul_le_mul_of_nonneg_left hfx₂.le hb
        exact hfle.trans_lt (add_lt_add_of_lt_of_le h1 h2)
    · intro i
      change g' i (a • x₁ + b • x₂) < a * u₁ i + b * u₂ i
      have hgle : g' i (a • x₁ + b • x₂) ≤ a * g' i x₁ + b * g' i x₂ :=
        (hg' i).2 trivial trivial ha hb hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simp only [zero_mul, one_mul, zero_add] at hgle ⊢
        exact hgle.trans_lt (hgx₂ i)
      · have h1 : a * g' i x₁ < a * u₁ i := mul_lt_mul_of_pos_left (hgx₁ i) ha_pos
        have h2 : b * g' i x₂ ≤ b * u₂ i := mul_le_mul_of_nonneg_left (hgx₂ i).le hb
        exact hgle.trans_lt (add_lt_add_of_lt_of_le h1 h2)
  have h0_not_mem : (0 : ℝ × (ι → ℝ)) ∉ C := by
    rintro ⟨x, hx, hfx, hgx⟩
    exact hno' ⟨x, hx, hfx, fun i ↦ (hgx i).le⟩
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hC_conv hC_open h0_not_mem
  have hφ_pos : ∀ p ∈ C, 0 < φ p := fun p hp ↦ by simpa using hφ p hp
  let μ₀ : ℝ := φ (1, 0)
  let μ : ι → ℝ := fun i ↦ φ (0, Pi.single i 1)
  have hφ_apply : ∀ (r : ℝ) (u : ι → ℝ), φ (r, u) = r * μ₀ + ∑ i, u i * μ i := by
    intro r u
    have hdecomp : (r, u) = r • (1, (0 : ι → ℝ)) + ∑ i, u i • (0, Pi.single i (1 : ℝ)) := by
      ext
      · rw [Prod.fst_add, Prod.fst_sum]
        simp
      · simp only [Prod.snd_add, Prod.smul_mk, smul_zero, zero_add]
        rw [Prod.snd_sum, Finset.sum_apply]
        simp [Pi.single_apply]
    rw [hdecomp, map_add, map_sum, map_smul, smul_eq_mul]
    simp_rw [map_smul, smul_eq_mul]
    rfl
  have hμ₀_nonneg : 0 ≤ μ₀ := by
    by_contra hlt
    push Not at hlt
    let c₀ : ℝ := ∑ i, (g' i x_ε + 1) * μ i
    let R : ℝ := max (f x_ε + 1) (-c₀ / μ₀)
    have hmem : (R, fun i ↦ g' i x_ε + 1) ∈ C :=
      ⟨x_ε, hx_ε, lt_of_lt_of_le (lt_add_one (f x_ε)) (le_max_left _ _),
        fun i ↦ lt_add_one (g' i x_ε)⟩
    have hpos := hφ_pos _ hmem
    rw [hφ_apply] at hpos
    have hR : -c₀ / μ₀ ≤ R := le_max_right _ _
    have hmul : R * μ₀ ≤ (-c₀ / μ₀) * μ₀ := mul_le_mul_of_nonpos_right hR hlt.le
    rw [div_mul_cancel₀ _ hlt.ne] at hmul
    change R * μ₀ + c₀ > 0 at hpos
    linarith
  have hμ_nonneg : ∀ i₀, 0 ≤ μ i₀ := by
    intro i₀
    by_contra hlt
    push Not at hlt
    let c₁ : ℝ := (f x_ε + 1) * μ₀ + ∑ i ∈ Finset.univ.erase i₀, (g' i x_ε + 1) * μ i
    let U₀ : ℝ := max (g' i₀ x_ε + 1) (-c₁ / μ i₀)
    let u : ι → ℝ := fun i ↦ if i = i₀ then U₀ else g' i x_ε + 1
    have hmem : (f x_ε + 1, u) ∈ C := by
      refine ⟨x_ε, hx_ε, lt_add_one (f x_ε), fun i ↦ ?_⟩
      by_cases hi : i = i₀
      · subst hi
        simp only [u, ↓reduceIte]
        exact lt_of_lt_of_le (lt_add_one (g' i x_ε)) (le_max_left _ _)
      · simp only [u, hi, ↓reduceIte]
        exact lt_add_one (g' i x_ε)
    have hpos := hφ_pos _ hmem
    rw [hφ_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hpos
    have hu₀ : u i₀ = U₀ := by simp [u]
    have hsum_er : ∑ i ∈ Finset.univ.erase i₀, u i * μ i =
        ∑ i ∈ Finset.univ.erase i₀, (g' i x_ε + 1) * μ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [u, Finset.ne_of_mem_erase hi]
    rw [hu₀, hsum_er] at hpos
    have hU : -c₁ / μ i₀ ≤ U₀ := le_max_right _ _
    have hmul : U₀ * μ i₀ ≤ (-c₁ / μ i₀) * μ i₀ := mul_le_mul_of_nonpos_right hU hlt.le
    rw [div_mul_cancel₀ _ hlt.ne] at hmul
    linarith
  have hlin_nonneg : ∀ x ∈ Ω ∩ H, 0 ≤ f x * μ₀ + ∑ i, g' i x * μ i := by
    intro x hx
    by_contra hlt
    push Not at hlt
    set S : ℝ := f x * μ₀ + ∑ i, g' i x * μ i
    let D : ℝ := μ₀ + ∑ i, μ i + 1
    have hD_pos : 0 < D := by
      have hsum : 0 ≤ ∑ i, μ i := Finset.sum_nonneg fun i _ ↦ hμ_nonneg i
      linarith
    let δ : ℝ := (-S / 2) / D
    have hδ_pos : 0 < δ := div_pos (by linarith) hD_pos
    have hmem : (f x + δ, fun i ↦ g' i x + δ) ∈ C :=
      ⟨x, hx, lt_add_of_pos_right _ hδ_pos, fun i ↦ lt_add_of_pos_right _ hδ_pos⟩
    have hpos := hφ_pos _ hmem
    rw [hφ_apply] at hpos
    have hexpand : (f x + δ) * μ₀ + ∑ i, (g' i x + δ) * μ i =
        S + δ * (μ₀ + ∑ i, μ i) := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, S]
      ring
    rw [hexpand] at hpos
    have hle1 : δ * (μ₀ + ∑ i, μ i) ≤ δ * D :=
      mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
    have hle2 : δ * D = -S / 2 := div_mul_cancel₀ (-S / 2) hD_pos.ne'
    linarith
  have hμ₀_pos : 0 < μ₀ := by
    rcases eq_or_lt_of_le hμ₀_nonneg with h0 | hpos
    · exfalso
      have hxe := hlin_nonneg x_ε hx_ε
      rw [← h0, mul_zero, zero_add] at hxe
      have hμ_zero : ∀ i, μ i = 0 := by
        intro i
        by_contra hine
        have hipos : 0 < μ i := lt_of_le_of_ne (hμ_nonneg i) (Ne.symm hine)
        have hterm : g' i x_ε * μ i < 0 := mul_neg_of_neg_of_pos (hx_ε_lt i) hipos
        have hsum_er : ∑ j ∈ Finset.univ.erase i, g' j x_ε * μ j ≤ 0 :=
          Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hx_ε_lt j).le (hμ_nonneg j)
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hxe
        linarith
      have hmem : (f x_ε + 1, fun i ↦ g' i x_ε + 1) ∈ C :=
        ⟨x_ε, hx_ε, lt_add_one (f x_ε), fun i ↦ lt_add_one (g' i x_ε)⟩
      have hpos := hφ_pos _ hmem
      rw [hφ_apply, ← h0] at hpos
      simp [hμ_zero] at hpos
    · exact hpos
  refine ⟨fun i ↦ μ i / μ₀, fun i ↦ div_nonneg (hμ_nonneg i) hμ₀_nonneg, fun x hx ↦ ?_⟩
  have hle := div_nonneg (hlin_nonneg x hx) hμ₀_nonneg
  have heq : (f x * μ₀ + ∑ i, g' i x * μ i) / μ₀ = f x + ∑ i, (μ i / μ₀) * g' i x := by
    rw [add_div, mul_div_cancel_right₀ _ hμ₀_pos.ne', Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rwa [heq] at hle

private lemma exists_linear_lower_bound_on_cone {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω H : Set E} (hΩ : Convex ℝ Ω)
    (hH : Convex ℝ H) {x_ε : E} (hx_ε_int : x_ε ∈ intrinsicInterior ℝ Ω) (hx_ε_H : x_ε ∈ H)
    (hH_scale : ∀ v ∈ (affineSpan ℝ Ω).direction, x_ε + v ∈ H → ∀ t : ℝ, x_ε + t • v ∈ H)
    {F : E → ℝ} (hF_conv : ConvexOn ℝ Set.univ F) (hF_nonneg : ∀ x ∈ Ω ∩ H, 0 ≤ F x) :
    ∃ α : (affineSpan ℝ Ω).direction →ₗ[ℝ] ℝ,
      (∀ v : (affineSpan ℝ Ω).direction, x_ε + (v : E) ∈ H → α v = 0) ∧
      (∀ (x : E) (hx : x ∈ Ω),
        α ⟨x - x_ε, vsub_mem_vectorSpan ℝ (subset_affineSpan ℝ Ω hx)
          (subset_affineSpan ℝ Ω (intrinsicInterior_subset hx_ε_int))⟩ ≤ F x) := by
  let V := (affineSpan ℝ Ω).direction
  have hx_ε_Ω : x_ε ∈ Ω := intrinsicInterior_subset hx_ε_int
  let U_Ω : Set V := {v : V | x_ε + (v : E) ∈ intrinsicInterior ℝ Ω}
  have h0_U : (0 : V) ∈ U_Ω := by simpa [U_Ω] using hx_ε_int
  let eA : V ≃ₜ affineSpan ℝ Ω :=
    { toFun := fun v ↦ ⟨x_ε + (v : E), add_comm x_ε (v : E) ▸
        AffineSubspace.vadd_mem_of_mem_direction v.2 (subset_affineSpan ℝ Ω hx_ε_Ω)⟩
      invFun := fun y ↦ ⟨(y : E) - x_ε, vsub_mem_vectorSpan ℝ y.2 (subset_affineSpan ℝ Ω hx_ε_Ω)⟩
      left_inv := fun v ↦ Subtype.ext (add_sub_cancel_left x_ε (v : E))
      right_inv := fun y ↦ Subtype.ext (add_sub_cancel x_ε (y : E))
      continuous_toFun := (continuous_const.add continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk _ }
  have hU_eq : U_Ω = interior {v : V | x_ε + (v : E) ∈ Ω} := by
    have hpre : eA ⁻¹' ((↑) ⁻¹' Ω : Set (affineSpan ℝ Ω)) = {v : V | x_ε + (v : E) ∈ Ω} := rfl
    rw [← hpre, ← eA.preimage_interior]
    ext v
    simp only [U_Ω, mem_ofPred_eq, mem_preimage, mem_intrinsicInterior]
    constructor
    · rintro ⟨y, hy, hy_eq⟩
      exact (Subtype.ext hy_eq : y = eA v) ▸ hy
    · intro hv
      exact ⟨eA v, hv, rfl⟩
  have hU_open : IsOpen U_Ω := hU_eq ▸ isOpen_interior
  have hU_conv : Convex ℝ U_Ω := by
    rw [hU_eq]
    refine Convex.interior fun v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_
    simp only [mem_ofPred_eq, Submodule.coe_add, Submodule.coe_smul]
    rw [add_convex_combo x_ε _ _ hab]
    exact hΩ hv₁ hv₂ ha hb hab
  have hF_cont : Continuous F :=
    continuousOn_univ.mp (hF_conv.continuousOn isOpen_univ)
  let S₁ : Set (V × ℝ) := {p | p.1 ∈ U_Ω ∧ F (x_ε + (p.1 : E)) < p.2}
  let S₂ : Set (V × ℝ) := {p | x_ε + (p.1 : E) ∈ H ∧ p.2 < 0}
  have hS₁_open : IsOpen S₁ := by
    have heq : S₁ = (U_Ω ×ˢ Set.univ) ∩ {p : V × ℝ | F (x_ε + (p.1 : E)) < p.2} := by
      ext p
      simp [S₁]
    rw [heq]
    refine (hU_open.prod isOpen_univ).inter (isOpen_lt ?_ continuous_snd)
    exact hF_cont.comp (continuous_const.add (continuous_subtype_val.comp continuous_fst))
  have hS₁_conv : Convex ℝ S₁ := by
    rintro ⟨v₁, r₁⟩ ⟨hv₁, hr₁⟩ ⟨v₂, r₂⟩ ⟨hv₂, hr₂⟩ a b ha hb hab
    refine ⟨hU_conv hv₁ hv₂ ha hb hab, ?_⟩
    change F (x_ε + ((a • v₁ + b • v₂ : V) : E)) < a * r₁ + b * r₂
    simp only [Submodule.coe_add, Submodule.coe_smul]
    rw [add_convex_combo x_ε _ _ hab]
    have hFle : F (a • (x_ε + (v₁ : E)) + b • (x_ε + (v₂ : E))) ≤
        a * F (x_ε + (v₁ : E)) + b * F (x_ε + (v₂ : E)) :=
      hF_conv.2 (mem_univ _) (mem_univ _) ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simp only [zero_mul, one_mul, zero_add] at hFle ⊢
      exact hFle.trans_lt hr₂
    · exact hFle.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr₁ ha_pos)
        (mul_le_mul_of_nonneg_left hr₂.le hb))
  have hS₂_conv : Convex ℝ S₂ := by
    rintro ⟨v₁, r₁⟩ ⟨hv₁, hr₁⟩ ⟨v₂, r₂⟩ ⟨hv₂, hr₂⟩ a b ha hb hab
    simp only [S₂, mem_ofPred_eq, Prod.smul_mk, Prod.fst_add, Prod.snd_add, Submodule.coe_add,
      Submodule.coe_smul, smul_eq_mul]
    refine ⟨?_, ?_⟩
    · rw [add_convex_combo x_ε _ _ hab]
      exact hH hv₁ hv₂ ha hb hab
    · change a * r₁ + b * r₂ < 0
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · rw [zero_add] at hab; subst hab; simp [hr₂]
      · exact (add_lt_add_of_lt_of_le (mul_neg_of_pos_of_neg ha_pos hr₁)
          (mul_nonpos_of_nonneg_of_nonpos hb hr₂.le)).trans_eq (add_zero 0)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]
    rintro ⟨v, r⟩ ⟨hvU, hr1⟩ ⟨hvH, hr2⟩
    have hFge : 0 ≤ F (x_ε + (v : E)) := hF_nonneg _ ⟨intrinsicInterior_subset hvU, hvH⟩
    linarith
  obtain ⟨ψ, u, hψ₁, hψ₂⟩ := geometric_hahn_banach_open hS₁_conv hS₁_open hS₂_conv hdisj
  let β : ℝ := ψ (0, 1)
  have hψ0 : ψ ((0 : V), (0 : ℝ)) = 0 := ψ.map_zero
  have hψ_split : ∀ (v : V) (r : ℝ), ψ (v, r) = ψ (v, 0) + r * β := by
    intro v r
    have heq : (v, r) = (v, (0 : ℝ)) + r • ((0 : V), (1 : ℝ)) := by ext <;> simp
    rw [heq, map_add, map_smul, smul_eq_mul]
  have hu_nonpos : u ≤ 0 := by
    by_contra hu_pos
    push Not at hu_pos
    let r : ℝ := -u / (2 * (|β| + 1))
    have hr_neg : r < 0 := div_neg_of_neg_of_pos (by linarith) (by positivity)
    have hr_mem : ((0 : V), r) ∈ S₂ := ⟨by simpa using hx_ε_H, hr_neg⟩
    have hle := hψ₂ _ hr_mem
    rw [hψ_split, hψ0, zero_add] at hle
    have h1 : r * β ≤ |r * β| := le_abs_self _
    have h2 : |r * β| = (-r) * |β| := by
      rw [abs_mul, abs_of_neg hr_neg]
    have h3 : (-r) * |β| ≤ (-r) * (|β| + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (neg_pos.mpr hr_neg).le
    have h4 : (-r) * (|β| + 1) = u / 2 := by
      dsimp [r]
      have hne : (|β| + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have hβ_neg : β < 0 := by
    have hFxe : 0 ≤ F x_ε := hF_nonneg x_ε ⟨hx_ε_Ω, hx_ε_H⟩
    have hr_pos : 0 < F x_ε + 1 := by linarith
    have hmem : ((0 : V), F x_ε + 1) ∈ S₁ := ⟨h0_U, by simp⟩
    have hlt := hψ₁ _ hmem
    rw [hψ_split, hψ0, zero_add] at hlt
    have hmul_neg : (F x_ε + 1) * β < 0 := hlt.trans_le hu_nonpos
    exact neg_of_mul_neg_right hmul_neg hr_pos.le
  let α : V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ψ (v, 0) / (-β)
      map_add' := fun v₁ v₂ ↦ by
        have hadd : (v₁ + v₂, (0 : ℝ)) = (v₁, (0 : ℝ)) + (v₂, (0 : ℝ)) :=
          Prod.ext rfl (add_zero 0).symm
        rw [hadd, map_add, add_div]
      map_smul' := fun c v ↦ by
        have hcv : (c • v, (0 : ℝ)) = c • (v, (0 : ℝ)) := Prod.ext rfl (smul_zero c).symm
        rw [hcv, map_smul, smul_eq_mul, mul_div_assoc]
        rfl }
  have hψ_α : ∀ (v : V) (r : ℝ), ψ (v, r) = (-β) * (α v - r) := by
    intro v r
    rw [hψ_split]
    dsimp [α]
    have hβ0 : β ≠ 0 := hβ_neg.ne
    field_simp
    ring
  refine ⟨α, fun v hvH ↦ ?_, fun x hx ↦ ?_⟩
  · have hψ_zero : ψ (v, 0) = 0 := by
      by_contra hne
      let t : ℝ := (u + β - 1) / ψ (v, 0)
      have hmem : (t • v, (-1 : ℝ)) ∈ S₂ := ⟨hH_scale v v.2 hvH t, by norm_num⟩
      have hle := hψ₂ _ hmem
      have htv : (t • v, (0 : ℝ)) = t • (v, (0 : ℝ)) := by ext <;> simp
      rw [hψ_split, htv, map_smul, smul_eq_mul, neg_one_mul] at hle
      have hmul : t * ψ (v, 0) = u + β - 1 := div_mul_cancel₀ _ hne
      linarith
    simp [α, hψ_zero]
  · let v : V := ⟨x - x_ε, vsub_mem_vectorSpan ℝ (subset_affineSpan ℝ Ω hx)
      (subset_affineSpan ℝ Ω hx_ε_Ω)⟩
    have hU_le : ∀ w ∈ U_Ω, α w ≤ F (x_ε + (w : E)) := by
      intro w hw
      by_contra hlt
      push Not at hlt
      let δ : ℝ := (α w - F (x_ε + (w : E))) / 2
      have hδ_pos : 0 < δ := half_pos (sub_pos.mpr hlt)
      have hmem : (w, F (x_ε + (w : E)) + δ) ∈ S₁ := ⟨hw, lt_add_of_pos_right _ hδ_pos⟩
      have hlt_u := hψ₁ _ hmem
      rw [hψ_α] at hlt_u
      have hpos_negβ : 0 < -β := neg_pos.mpr hβ_neg
      have hpos_diff : 0 < α w - (F (x_ε + (w : E)) + δ) := by dsimp [δ]; linarith
      have hprod_pos : 0 < (-β) * (α w - (F (x_ε + (w : E)) + δ)) :=
        mul_pos hpos_negβ hpos_diff
      linarith
    change α v ≤ F x
    by_contra hlt
    push Not at hlt
    let Δ : ℝ := α v - F x
    have hΔ_pos : 0 < Δ := sub_pos.mpr hlt
    let s : ℝ := min (1 / 2 : ℝ) (Δ / (4 * (|F x_ε| + 1)))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hΔ_pos (by positivity))
    have hs_le_half : s ≤ 1 / 2 := min_le_left _ _
    let t : ℝ := 1 - s
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_lt_one : t < 1 := by dsimp [t]; linarith
    have ht_ge_half : 1 / 2 ≤ t := by dsimp [t]; linarith
    have htv_U : t • v ∈ U_Ω := by
      change x_ε + ((t • v : V) : E) ∈ intrinsicInterior ℝ Ω
      have heq : x_ε + ((t • v : V) : E) = (1 - t) • x_ε + t • x := by
        simp only [Submodule.coe_smul, v]
        module
      rw [heq]
      exact hΩ.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hx_ε_int (subset_intrinsicClosure hx)
        ⟨1 - t, t, sub_pos.mpr ht_lt_one, ht_pos, sub_add_cancel 1 t, rfl⟩
    have hle := hU_le (t • v) htv_U
    have heq : x_ε + ((t • v : V) : E) = (1 - t) • x_ε + t • x := by
      simp only [Submodule.coe_smul, v]
      module
    rw [map_smul, smul_eq_mul, heq] at hle
    have hF_conv_le : F ((1 - t) • x_ε + t • x) ≤ (1 - t) * F x_ε + t * F x :=
      hF_conv.2 trivial trivial (sub_nonneg.mpr ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
    have h1 : t * Δ ≤ (1 - t) * F x_ε := by
      dsimp [Δ]
      linarith
    have h2 : (1 / 2) * Δ ≤ t * Δ := mul_le_mul_of_nonneg_right ht_ge_half hΔ_pos.le
    have h3 : (1 - t) * F x_ε ≤ s * |F x_ε| := by
      have h1t : 1 - t = s := by dsimp [t]; ring
      rw [h1t]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hs_pos.le
    have h4 : s * |F x_ε| ≤ (Δ / (4 * (|F x_ε| + 1))) * (|F x_ε| + 1) :=
      mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
        (by positivity)
    have h5 : (Δ / (4 * (|F x_ε| + 1))) * (|F x_ε| + 1) = Δ / 4 := by
      have hne : (|F x_ε| + 1 : ℝ) ≠ 0 := by positivity
      field_simp
    linarith

end ConvexFarkas

/-- **Convex Farkas lemma**: For convex functions `f, g₁, ..., g_m : E → ℝ` on a
finite-dimensional real inner product space `E` and a convex set `Ω ⊆ E` satisfying generalized
Slater's condition (existence of `x₀ ∈ intrinsicInterior ℝ Ω` with `g_i(x₀) ≤ 0` for affine `g_i`
and `g_i(x₀) < 0` for non-affine `g_i`), the system `x ∈ Ω, f(x) < 0, g_i(x) ≤ 0` has no
solution if and only if there exist nonnegative multipliers `lam : Fin m → ℝ` such that
`0 ≤ f(x) + ∑ i, lam i * g i x` for all `x ∈ Ω`. -/
theorem convex_farkas_lemma {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m : ℕ} (Ω : Set E) (hΩ : Convex ℝ Ω)
    (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (g : Fin m → E → ℝ) (hg : ∀ i, ConvexOn ℝ Set.univ (g i))
    (hslater : ∃ x₀ ∈ intrinsicInterior ℝ Ω,
      ∀ i, (IsAffineFun (g i) → g i x₀ ≤ 0) ∧ (¬ IsAffineFun (g i) → g i x₀ < 0)) :
    (¬ ∃ x ∈ Ω, f x < 0 ∧ ∀ i, g i x ≤ 0) ↔
      ∃ lam : Fin m → ℝ, (∀ i, 0 ≤ lam i) ∧ ∀ x ∈ Ω, 0 ≤ f x + ∑ i, lam i * g i x := by
  classical
  constructor
  · intro hno
    let P_aff : Set E := {x : E | ∀ i, IsAffineFun (g i) → g i x ≤ 0}
    let isEqIdx : Fin m → Prop := fun i ↦ IsAffineFun (g i) ∧ ∀ x ∈ Ω ∩ P_aff, g i x = 0
    obtain ⟨x_ε, hx_ε_int, hx_ε_P, hx_ε_eq, hx_ε_lt⟩ :=
      exists_strict_slater_point hΩ hg hslater
    have hx_ε_Ω : x_ε ∈ Ω := intrinsicInterior_subset hx_ε_int
    let H : Set E := {x : E | ∀ i, isEqIdx i → g i x = 0}
    have hH_conv : Convex ℝ H := by
      intro x hx y hy a b ha hb hab i hi
      exact convex_setOf_eq_zero_of_isAffineFun hi.1 (hx i hi) (hy i hi) ha hb hab
    have hx_ε_H : x_ε ∈ H := fun i hi ↦ hx_ε_eq i hi
    let OffEq := {i : Fin m // ¬ isEqIdx i}
    have hno' : ¬ ∃ x ∈ Ω ∩ H, f x < 0 ∧ ∀ i : OffEq, g i.1 x ≤ 0 := by
      rintro ⟨x, ⟨hxΩ, hxH⟩, hfx, hgx⟩
      refine hno ⟨x, hxΩ, hfx, fun i ↦ ?_⟩
      by_cases hi : isEqIdx i
      · exact (hxH i hi).le
      · exact hgx ⟨i, hi⟩
    obtain ⟨lam', hlam'_nonneg, hF_nonneg⟩ :=
      exists_nonneg_multipliers_off_eq hΩ hH_conv ⟨hx_ε_Ω, hx_ε_H⟩ hf
        (fun i : OffEq ↦ hg i.1) (fun i : OffEq ↦ hx_ε_lt i.1 i.2) hno'
    let F : E → ℝ := fun x ↦ f x + ∑ i : OffEq, lam' i * g i.1 x
    have hF_conv : ConvexOn ℝ Set.univ F := by
      refine hf.add ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hgi : g i.1 (a • x + b • y) ≤ a * g i.1 x + b * g i.1 y :=
        (hg i.1).2 (mem_univ x) (mem_univ y) ha hb hab
      have hli := hlam'_nonneg i
      calc
        lam' i * g i.1 (a • x + b • y) ≤ lam' i * (a * g i.1 x + b * g i.1 y) :=
          mul_le_mul_of_nonneg_left hgi hli
        _ = a * (lam' i * g i.1 x) + b * (lam' i * g i.1 y) := by ring
    let I_eq : Finset (Fin m) := Finset.univ.filter isEqIdx
    have hℓ_eq_ex : ∀ i ∈ I_eq, ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ x : E, g i x = ℓ (x - x_ε) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      obtain ⟨ℓ, c, hℓc⟩ := hi.2.1
      have h0 : ℓ x_ε + c = 0 := by simpa [hℓc] using hx_ε_eq i hi.2
      refine ⟨ℓ, fun x ↦ ?_⟩
      rw [hℓc x, map_sub]
      linarith
    choose ℓ_eq hℓ_eq using hℓ_eq_ex
    have hH_scale :
        ∀ v ∈ (affineSpan ℝ Ω).direction, x_ε + v ∈ H → ∀ t : ℝ, x_ε + t • v ∈ H := by
      intro v _ hvH t i hi
      have hi_mem : i ∈ I_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      have h1 : ℓ_eq i hi_mem v = 0 := by
        have := hvH i hi
        rwa [hℓ_eq i hi_mem, add_sub_cancel_left] at this
      rw [hℓ_eq i hi_mem, add_sub_cancel_left, map_smul, h1, smul_zero]
    obtain ⟨α, hα_ker, hα_le⟩ :=
      exists_linear_lower_bound_on_cone hΩ hH_conv hx_ε_int hx_ε_H hH_scale hF_conv hF_nonneg
    let V := (affineSpan ℝ Ω).direction
    have hα_nonneg :
        ∀ v : V, (∀ (i : Fin m) (hi : i ∈ I_eq), ℓ_eq i hi (v : E) ≤ 0) → 0 ≤ α v := by
      intro v hv_le
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), x_ε + t • (v : E) ∈ Ω :=
        TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_ε_int v.2
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev
      let I_lt : Finset (Fin m) := Finset.univ.filter (fun i ↦ IsAffineFun (g i) ∧ ¬ isEqIdx i)
      have hℓ_lt_ex : ∀ i ∈ I_lt, ∃ ℓ : E →ₗ[ℝ] ℝ, ∀ t : ℝ,
          g i (x_ε + t • (v : E)) = g i x_ε + t * ℓ (v : E) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        obtain ⟨ℓ, c, hℓc⟩ := hi.2.1
        refine ⟨ℓ, fun t ↦ ?_⟩
        simp only [hℓc, map_add, map_smul, smul_eq_mul]
        ring
      choose ℓ_lt hℓ_lt using hℓ_lt_ex
      have ht_exists : ∃ t : ℝ, 0 < t ∧ t < δ₀ ∧
          ∀ (i : Fin m) (hi : i ∈ I_lt), g i (x_ε + t • (v : E)) ≤ 0 := by
        by_cases hI_lt : I_lt.Nonempty
        · let δ₁ : ℝ := I_lt.inf' hI_lt (fun i ↦ -g i x_ε)
          have hδ₁_pos : 0 < δ₁ := by
            rw [Finset.lt_inf'_iff]
            intro i hi
            rw [Finset.mem_filter] at hi
            exact neg_pos.mpr (hx_ε_lt i hi.2.2)
          let M : ℝ := 1 + ∑ i ∈ I_lt.attach, |ℓ_lt i.1 i.2 (v : E)|
          have hM_pos : 0 < M := by
            have hsum : 0 ≤ ∑ i ∈ I_lt.attach, |ℓ_lt i.1 i.2 (v : E)| :=
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
            linarith
          let t : ℝ := min (δ₀ / 2) (δ₁ / M)
          have ht_pos : 0 < t := lt_min (half_pos hδ₀_pos) (div_pos hδ₁_pos hM_pos)
          have ht_lt : t < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
          refine ⟨t, ht_pos, ht_lt, fun i hi ↦ ?_⟩
          rw [hℓ_lt i hi]
          have hδ₁_le : δ₁ ≤ -g i x_ε := Finset.inf'_le (fun j ↦ -g j x_ε) hi
          have habs_le : |ℓ_lt i hi (v : E)| ≤ M := by
            have hle_sum : |ℓ_lt i hi (v : E)| ≤
                ∑ j ∈ I_lt.attach, |ℓ_lt j.1 j.2 (v : E)| :=
              Finset.single_le_sum (f := fun j : {x // x ∈ I_lt} ↦ |ℓ_lt j.1 j.2 (v : E)|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_attach I_lt ⟨i, hi⟩)
            linarith
          have h1 : t * ℓ_lt i hi (v : E) ≤ t * |ℓ_lt i hi (v : E)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
          have h2 : t * |ℓ_lt i hi (v : E)| ≤ (δ₁ / M) * M :=
            mul_le_mul (min_le_right _ _) habs_le (abs_nonneg _) (by positivity)
          have h3 : (δ₁ / M) * M = δ₁ := div_mul_cancel₀ δ₁ hM_pos.ne'
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hI_lt
          exact ⟨δ₀ / 2, half_pos hδ₀_pos, half_lt_self hδ₀_pos, fun i hi ↦ by simp [hI_lt] at hi⟩
      obtain ⟨t, ht_pos, ht_lt, ht_lt_le⟩ := ht_exists
      have hmem_ΩP : x_ε + t • (v : E) ∈ Ω ∩ P_aff := by
        refine ⟨hδ₀ (by simpa [Real.dist_eq, abs_of_pos ht_pos] using ht_lt), fun i hi_aff ↦ ?_⟩
        by_cases hi_eq : isEqIdx i
        · have hi_mem : i ∈ I_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_eq⟩
          rw [hℓ_eq i hi_mem, add_sub_cancel_left, map_smul, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos ht_pos.le (hv_le i hi_mem)
        · exact ht_lt_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_aff, hi_eq⟩)
      have hv_eq : ∀ (i : Fin m) (hi : i ∈ I_eq), ℓ_eq i hi (v : E) = 0 := by
        intro i hi
        have hg0 : g i (x_ε + t • (v : E)) = 0 := (Finset.mem_filter.mp hi).2.2 _ hmem_ΩP
        rw [hℓ_eq i hi, add_sub_cancel_left, map_smul, smul_eq_mul, mul_eq_zero] at hg0
        exact hg0.resolve_left ht_pos.ne'
      have hvH : x_ε + (v : E) ∈ H := by
        intro i hi
        have hi_mem : i ∈ I_eq := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hℓ_eq i hi_mem, add_sub_cancel_left, hv_eq i hi_mem]
      rw [hα_ker v hvH]
    let d : ℕ := Module.finrank ℝ V
    let e : Module.Basis (Fin d) ℝ V := Module.finBasis ℝ V
    let M : Matrix (Fin d) I_eq ℝ := Matrix.of fun j i ↦ -ℓ_eq i.1 i.2 (e j : E)
    let b_vec : Fin d → ℝ := fun j ↦ α (e j)
    have hdual : ∀ y : Fin d → ℝ, 0 ≤ Mᵀ *ᵥ y → 0 ≤ b_vec ⬝ᵥ y := by
      intro y hy
      let v : V := ∑ j : Fin d, y j • e j
      have hv_le : ∀ (i : Fin m) (hi : i ∈ I_eq), ℓ_eq i hi (v : E) ≤ 0 := by
        intro i hi
        have hyi := hy ⟨i, hi⟩
        change 0 ≤ ∑ j : Fin d, (-ℓ_eq i hi (e j : E)) * y j at hyi
        have hv_eq : ℓ_eq i hi (v : E) = ∑ j : Fin d, ℓ_eq i hi (e j : E) * y j := by
          simp [v, map_sum, map_smul, smul_eq_mul, mul_comm]
        simp only [neg_mul, Finset.sum_neg_distrib] at hyi
        linarith
      have hαv : 0 ≤ α v := hα_nonneg v hv_le
      have hdot : b_vec ⬝ᵥ y = α v := by
        simp [b_vec, v, dotProduct, map_sum, map_smul, smul_eq_mul, mul_comm]
      rwa [hdot]
    obtain ⟨lam_eq, hlam_eq_nonneg, hM_eq⟩ := (M.exists_nonneg_mulVec_eq_iff b_vec).mpr hdual
    have hα_sum : ∀ v : V, α v + ∑ i : I_eq, lam_eq i * ℓ_eq i.1 i.2 (v : E) = 0 := by
      intro v
      have hbasis : ∀ j : Fin d, α (e j) + ∑ i : I_eq, lam_eq i * ℓ_eq i.1 i.2 (e j : E) = 0 := by
        intro j
        have hj := congrFun hM_eq j
        change ∑ i : I_eq, (-ℓ_eq i.1 i.2 (e j : E)) * lam_eq i = α (e j) at hj
        simp only [neg_mul, Finset.sum_neg_distrib, mul_comm (ℓ_eq _ _ _)] at hj
        linarith
      have hv_repr : v = ∑ j : Fin d, e.repr v j • e j := (e.sum_repr v).symm
      rw [hv_repr]
      simp only [map_sum, map_smul, smul_eq_mul, Submodule.coe_sum, Submodule.coe_smul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have heq : e.repr v j * α (e j) +
          ∑ i : I_eq, lam_eq i * (e.repr v j * ℓ_eq i.1 i.2 (e j : E)) =
          e.repr v j * (α (e j) + ∑ i : I_eq, lam_eq i * ℓ_eq i.1 i.2 (e j : E)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [heq, hbasis j, mul_zero]
    let lam : Fin m → ℝ := fun i ↦
      if hi : isEqIdx i then lam_eq ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      else lam' ⟨i, hi⟩
    refine ⟨lam, fun i ↦ ?_, fun x hx ↦ ?_⟩
    · by_cases hi : isEqIdx i
      · simp only [lam, hi, ↓reduceDIte]; exact hlam_eq_nonneg _
      · simp only [lam, hi, ↓reduceDIte]; exact hlam'_nonneg _
    · let v : V := ⟨x - x_ε, vsub_mem_vectorSpan ℝ (subset_affineSpan ℝ Ω hx)
        (subset_affineSpan ℝ Ω hx_ε_Ω)⟩
      have h1 : α v ≤ F x := hα_le x hx
      have h2 : α v + ∑ i : I_eq, lam_eq i * g i.1 x = 0 := by
        have hsum_g : ∑ i : I_eq, lam_eq i * g i.1 x =
            ∑ i : I_eq, lam_eq i * ℓ_eq i.1 i.2 (v : E) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hℓ_eq i.1 i.2 x]
        rw [hsum_g, hα_sum v]
      have hsplit : ∑ i : Fin m, lam i * g i x =
          (∑ i : I_eq, lam_eq i * g i.1 x) + (∑ i : OffEq, lam' i * g i.1 x) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin m)) isEqIdx]
        congr 1
        · have hsub_eq : ∑ i ∈ I_eq, lam i * g i x = ∑ i : I_eq, lam i.1 * g i.1 x :=
            (Finset.sum_coe_sort I_eq (fun i ↦ lam i * g i x)).symm
          rw [hsub_eq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi : isEqIdx i.1 := (Finset.mem_filter.mp i.2).2
          simp [lam, hi]
        · let I_off : Finset (Fin m) := Finset.univ.filter (fun i ↦ ¬ isEqIdx i)
          have hsub : ∑ i ∈ I_off, lam i * g i x = ∑ i : OffEq, lam i.1 * g i.1 x :=
            Finset.sum_subtype I_off (fun i ↦ Finset.mem_filter.trans
              ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ i, h⟩⟩) (fun i ↦ lam i * g i x)
          rw [hsub]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [lam, i.2]
      dsimp [F] at h1
      linarith
  · rintro ⟨lam, hlam_nonneg, hnonneg⟩ ⟨x, hxΩ, hfx, hgx⟩
    have h1 := hnonneg x hxΩ
    have h2 : ∑ i, lam i * g i x ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam_nonneg i) (hgx i)
    linarith

/-! ### Nonhomogeneous Farkas lemma and counterexample -/

/-- **Repaired nonhomogeneous Farkas lemma**: Given `A : Matrix (Fin p) (Fin q) ℝ`,
`b : Fin p → ℝ`, `c : Fin q → ℝ`, and constraint feasibility
`∃ y₀ : Fin p → ℝ, 0 ≤ y₀ ∧ Aᵀ *ᵥ y₀ ≤ c`, the linear system
`Aᵀ *ᵥ y ≤ c, b ⬝ᵥ y < 0, 0 ≤ y` has no solution `y : Fin p → ℝ` if and only if there exists
`x : Fin q → ℝ` with `0 ≤ x`, `0 ≤ A *ᵥ x + b`, and `c ⬝ᵥ x ≤ 0`. -/
theorem nonhomog_farkas_repaired {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (b : Fin p → ℝ) (c : Fin q → ℝ)
    (hfeas : ∃ y₀ : Fin p → ℝ, 0 ≤ y₀ ∧ Aᵀ *ᵥ y₀ ≤ c) :
    (¬ ∃ y : Fin p → ℝ, Aᵀ *ᵥ y ≤ c ∧ b ⬝ᵥ y < 0 ∧ 0 ≤ y) ↔
      ∃ x : Fin q → ℝ, 0 ≤ x ∧ 0 ≤ A *ᵥ x + b ∧ c ⬝ᵥ x ≤ 0 := by
  let M : Matrix (Fin p ⊕ Unit) (Fin q) ℝ :=
    Matrix.of fun r j ↦ Sum.elim (fun i ↦ -A i j) (fun _ ↦ c j) r
  let rhs : Fin p ⊕ Unit → ℝ := Sum.elim b (fun _ ↦ 0)
  have hM_inl (x : Fin q → ℝ) (i : Fin p) : (M *ᵥ x) (Sum.inl i) = -(A *ᵥ x) i := by
    simp [M, Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  have hM_inr (x : Fin q → ℝ) : (M *ᵥ x) (Sum.inr ()) = c ⬝ᵥ x := by
    simp [M, Matrix.mulVec, dotProduct]
  have hprimal :
      (∃ x : Fin q → ℝ, 0 ≤ x ∧ 0 ≤ A *ᵥ x + b ∧ c ⬝ᵥ x ≤ 0) ↔
        ∃ x : Fin q → ℝ, 0 ≤ x ∧ M *ᵥ x ≤ rhs := by
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    constructor
    · rintro ⟨hAxb, hcx⟩ r
      cases r with
      | inl i =>
        have hi := hAxb i
        simp only [Pi.zero_apply, Pi.add_apply] at hi
        rw [hM_inl]
        change -(A *ᵥ x) i ≤ b i
        linarith
      | inr u =>
        cases u
        rw [hM_inr]
        exact hcx
    · intro hMx
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := hMx (Sum.inl i)
        rw [hM_inl] at hi
        change 0 ≤ (A *ᵥ x) i + b i
        change -(A *ᵥ x) i ≤ b i at hi
        linarith
      · have hu := hMx (Sum.inr ())
        rwa [hM_inr] at hu
  rw [hprimal, M.exists_nonneg_mulVec_le_iff rhs]
  have hMt (w : Fin p ⊕ Unit → ℝ) (j : Fin q) :
      (Mᵀ *ᵥ w) j = -(Aᵀ *ᵥ fun i ↦ w (Sum.inl i)) j + w (Sum.inr ()) * c j := by
    simp only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_sum_type,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
      Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
    ring
  have hdot (w : Fin p ⊕ Unit → ℝ) :
      rhs ⬝ᵥ w = b ⬝ᵥ (fun i ↦ w (Sum.inl i)) := by
    simp [rhs, dotProduct, Fintype.sum_sum_type]
  push Not
  have hLHS_iff :
      (∀ y : Fin p → ℝ, Aᵀ *ᵥ y ≤ c → b ⬝ᵥ y < 0 → ¬ 0 ≤ y) ↔
        (∀ y : Fin p → ℝ, Aᵀ *ᵥ y ≤ c → 0 ≤ y → 0 ≤ b ⬝ᵥ y) := by
    refine forall_congr' fun y ↦ forall_congr' fun _ ↦ ?_
    rw [imp_not_comm, not_lt]
  rw [hLHS_iff]
  constructor
  · intro hLHS w hw0 hMw
    let y : Fin p → ℝ := fun i ↦ w (Sum.inl i)
    let t : ℝ := w (Sum.inr ())
    have hy0 : 0 ≤ y := fun i ↦ hw0 (Sum.inl i)
    have ht0 : 0 ≤ t := hw0 (Sum.inr ())
    have hAy : ∀ j, (Aᵀ *ᵥ y) j ≤ t * c j := by
      intro j
      have hj := hMw j
      rw [hMt] at hj
      change 0 ≤ -(Aᵀ *ᵥ y) j + t * c j at hj
      linarith
    rw [hdot]
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · by_contra hby_neg
      push Not at hby_neg
      obtain ⟨y₀, hy₀0, hAy₀⟩ := hfeas
      let N : ℝ := (|b ⬝ᵥ y₀| + 1) / (-(b ⬝ᵥ y))
      have hN_pos : 0 < N := div_pos (by positivity) (neg_pos.mpr hby_neg)
      let y' : Fin p → ℝ := y₀ + N • y
      have hy'0 : 0 ≤ y' := fun i ↦ add_nonneg (hy₀0 i) (mul_nonneg hN_pos.le (hy0 i))
      have hAy' : Aᵀ *ᵥ y' ≤ c := by
        intro j
        have h1 : (Aᵀ *ᵥ y') j = (Aᵀ *ᵥ y₀) j + N * (Aᵀ *ᵥ y) j := by
          simp [y', Matrix.mulVec_add, Matrix.mulVec_smul]
        have h2 : (Aᵀ *ᵥ y) j ≤ 0 := by simpa [← ht_zero] using hAy j
        have h3 : N * (Aᵀ *ᵥ y) j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN_pos.le h2
        linarith [hAy₀ j]
      have hby' : 0 ≤ b ⬝ᵥ y' := hLHS y' hAy' hy'0
      have hby'_eq : b ⬝ᵥ y' = b ⬝ᵥ y₀ + N * (b ⬝ᵥ y) := by
        simp [y', dotProduct_add, dotProduct_smul]
      have hN_mul : N * (b ⬝ᵥ y) = -(|b ⬝ᵥ y₀| + 1) := by
        dsimp [N]
        have hne : b ⬝ᵥ y ≠ 0 := hby_neg.ne
        field_simp
      linarith [le_abs_self (b ⬝ᵥ y₀)]
    · let y' : Fin p → ℝ := t⁻¹ • y
      have hy'0 : 0 ≤ y' := fun i ↦ mul_nonneg (inv_nonneg.mpr ht_pos.le) (hy0 i)
      have hAy' : Aᵀ *ᵥ y' ≤ c := by
        intro j
        have h1 : (Aᵀ *ᵥ y') j = t⁻¹ * (Aᵀ *ᵥ y) j := by
          simp [y', Matrix.mulVec_smul]
        have h2 : t⁻¹ * (Aᵀ *ᵥ y) j ≤ t⁻¹ * (t * c j) :=
          mul_le_mul_of_nonneg_left (hAy j) (inv_nonneg.mpr ht_pos.le)
        have h3 : t⁻¹ * (t * c j) = c j := inv_mul_cancel_left₀ ht_pos.ne' (c j)
        linarith
      have hby' : 0 ≤ b ⬝ᵥ y' := hLHS y' hAy' hy'0
      have hby'_eq : b ⬝ᵥ y' = t⁻¹ * (b ⬝ᵥ y) := by
        simp [y', dotProduct_smul]
      rw [hby'_eq] at hby'
      exact nonneg_of_mul_nonneg_right hby' (inv_pos.mpr ht_pos)
  · intro hRHS y hAy hy0
    let w : Fin p ⊕ Unit → ℝ := Sum.elim y (fun _ ↦ 1)
    have hw0 : 0 ≤ w := fun r ↦ by
      cases r with
      | inl i => exact hy0 i
      | inr u => exact zero_le_one
    have hMw : 0 ≤ Mᵀ *ᵥ w := fun j ↦ by
      rw [hMt]
      change 0 ≤ -(Aᵀ *ᵥ y) j + 1 * c j
      linarith [hAy j]
    simpa [hdot, w] using hRHS w hw0 hMw

/-- Explicit `2 × 2` counterexample demonstrating that the nonhomogeneous Farkas equivalence fails
without constraint feasibility `∃ y₀, 0 ≤ y₀ ∧ Aᵀ *ᵥ y₀ ≤ c`. -/
theorem nonhomog_farkas_counterexample :
    ∃ (p q : ℕ) (A : Matrix (Fin p) (Fin q) ℝ) (b : Fin p → ℝ) (c : Fin q → ℝ),
      (¬ ∃ y : Fin p → ℝ, Aᵀ *ᵥ y ≤ c ∧ b ⬝ᵥ y < 0 ∧ 0 ≤ y) ∧
      ¬ (∃ x : Fin q → ℝ, 0 ≤ x ∧ 0 ≤ A *ᵥ x + b ∧ c ⬝ᵥ x ≤ 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then (1 : ℝ) else -1
  let b : Fin 2 → ℝ := fun _ ↦ -1
  let c : Fin 2 → ℝ := fun _ ↦ -1
  refine ⟨2, 2, A, b, c, ?_, ?_⟩
  · rintro ⟨y, hAy, -, -⟩
    have h0 := hAy 0
    have h1 := hAy 1
    norm_num [A, c, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    linarith
  · rintro ⟨x, -, hAxb, -⟩
    have h0 := hAxb 0
    have h1 := hAxb 1
    norm_num [A, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    linarith

/-- Negation of the un-repaired nonhomogeneous Farkas statement without constraint feasibility. -/
theorem not_nonhomog_farkas_unrepaired :
    ¬ ∀ (p q : ℕ) (A : Matrix (Fin p) (Fin q) ℝ) (b : Fin p → ℝ) (c : Fin q → ℝ),
      (¬ ∃ y : Fin p → ℝ, Aᵀ *ᵥ y ≤ c ∧ b ⬝ᵥ y < 0 ∧ 0 ≤ y) ↔
        ∃ x : Fin q → ℝ, 0 ≤ x ∧ 0 ≤ A *ᵥ x + b ∧ c ⬝ᵥ x ≤ 0 := by
  intro h
  obtain ⟨p, q, A, b, c, h1, h2⟩ := nonhomog_farkas_counterexample
  exact h2 ((h p q A b c).mp h1)

end Papers.arxiv_2411_09187
