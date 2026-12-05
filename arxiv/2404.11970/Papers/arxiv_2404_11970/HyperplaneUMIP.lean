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

public import PaperLib.Analysis.NormedSpace.MazurIntersection.ModulusConvexity
public import PaperLib.Analysis.NormedSpace.MazurIntersection.Properties
public import PaperLib.Analysis.NormedSpace.MazurIntersection.Slices
public import Papers.arxiv_2404_11970.DualDentingModulus
public import Papers.arxiv_2404_11970.PrimalDentingModulus

import PaperLib.Analysis.NormedSpace.MazurIntersection.Characterizations
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Convex.Uniform.Modulus
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic

/-!
# Uniform Weak-Star Denting, Hyperplane UMIP, and Modulus Bounds (`arXiv:2404.11970`, Section 4)

This module formalizes Section 4 (Uniform w*-Denting and Hyperplane UMIP) of Deepak Gothwal,
*More on the (Uniform) Mazur Intersection Property* (`arXiv:2404.11970`).

## Main declarations

* `Papers.arxiv_2404_11970.hasHyperplaneMazurIntersectionProperty_iff_weakStarDenting`: Chen–Lin
  characterization of H-MIP via weak-star denting points.
* `Papers.arxiv_2404_11970.HasHyperplaneUniformMazurIntersectionProperty`,
  `HasHyperplaneUniformMazurIntersectionProperty.hasHyperplaneMazurIntersectionProperty`,
  `HasHyperplaneUniformMazurIntersectionProperty.hasUniformMazurIntersectionProperty`,
  `Papers.arxiv_2404_11970.hasHyperplaneUniformMazurIntersectionProperty_congr_equiv`:
  hyperplane uniform Mazur intersection property (H-UMIP), its implications to H-MIP and UMIP, and
  linear isometric invariance.
* `Papers.arxiv_2404_11970.IsUniformlyWeakStarDentingSlice`,
  `Papers.arxiv_2404_11970.weakStarSliceExclusionSet`,
  `Papers.arxiv_2404_11970.exists_beta_lt_alpha_of_isUniformlyWeakStarDentingSlice`: uniform
  weak-star denting in the slice-diameter sense `(I)`, weak-star slice exclusion sets
  $F_\varepsilon$, and simultaneous threshold widening.
* `Papers.arxiv_2404_11970.hyperplaneUMIP_tfae`,
  `Papers.arxiv_2404_11970.isUniformlyWeakStarDenting_tfae_of_two_le_rank`,
  `Papers.arxiv_2404_11970.isUniformlyWeakStarDenting_iff_uniformConvexSpace_strongDual`,
  `hasHyperplaneUniformMazurIntersectionProperty_iff_uniformConvexSpace_strongDual`:
  4-way Banach equivalence in all dimensions and 5-way Banach equivalence for `rank ≥ 2`.
* `Papers.arxiv_2404_11970.dualDentingModulus_div_four_le_modulusOfConvexity`,
  `Papers.arxiv_2404_11970.modulusOfConvexity_div_twenty_le_dualDentingModulus`,
  `Papers.arxiv_2404_11970.dualDentingModulus_div_four_le_sphereModulusOfConvexity`,
  `Papers.arxiv_2404_11970.sphereModulusOfConvexity_div_twenty_le_dualDentingModulus`:
  quantitative comparison inequalities between $d^*(t)$ and $\delta_{E^*}(t)$.

## Source correspondence

- `main.tex`, Section 4 (lines 483–490):
  `hasHyperplaneMazurIntersectionProperty_iff_weakStarDenting`.
- Lines 492–494: `HasHyperplaneUniformMazurIntersectionProperty`,
  `.hasHyperplaneMazurIntersectionProperty`, `.hasUniformMazurIntersectionProperty`.
- Lines 500–505, 525–528: `IsUniformlyWeakStarDentingSlice`, `weakStarSliceExclusionSet`.
- `\label{lem4}` (lines 507–512): `exists_beta_lt_alpha_of_isUniformlyWeakStarDentingSlice`.
- `\label{thm5}` (lines 530–541): `hyperplaneUMIP_tfae` (all dims),
  `isUniformlyWeakStarDenting_tfae_of_two_le_rank` (`2 ≤ Module.rank ℝ E`),
  `isUniformlyWeakStarDenting_iff_uniformConvexSpace_strongDual`,
  `hasHyperplaneUniformMazurIntersectionProperty_iff_uniformConvexSpace_strongDual`.
- `\label{ob1}` (lines 699–705): `dualDentingModulus_div_four_le_modulusOfConvexity`,
  `modulusOfConvexity_div_twenty_le_dualDentingModulus`,
  `dualDentingModulus_div_four_le_sphereModulusOfConvexity`,
  `sphereModulusOfConvexity_div_twenty_le_dualDentingModulus`.

## Formalization Notes

None for Section 4 (`\label{thm5}` requires `2 ≤ Module.rank ℝ E` for `IsUniformlyWeakStarDenting E`
because `d*(t) = 0` in dimension `≤ 1`, whereas the remaining 4 conditions are equivalent in all
dimensions via `hyperplaneUMIP_tfae`).
-/

public section

noncomputable section

open Metric Set Bornology NormedSpace

namespace Papers.arxiv_2404_11970

/-! ### H-MIP Characterization and H-UMIP Definition -/

section HMIPTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Chen–Lin characterization of H-MIP: a real normed space `E` has the hyperplane Mazur
intersection property if and only if every unit functional `f ∈ S(E*)` is a weak-star denting point
of the dual closed unit ball. -/
theorem hasHyperplaneMazurIntersectionProperty_iff_weakStarDenting :
    HasHyperplaneMazurIntersectionProperty E ↔
      ∀ f : StrongDual ℝ E, ‖f‖ = 1 → IsWeakStarDentingPoint f :=
  hasHyperplaneMazurIntersectionProperty_iff_forall_isWeakStarDentingPoint

end HMIPTheorem

section Definitions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

variable (E)

/-- `E` has the **hyperplane uniform Mazur intersection property** (H-UMIP) if for every `ε > 0`
and `M ≥ 1` there is `K > 0` such that every nonempty closed convex set `C ⊆ closedBall 0 M` on
which a unit functional `f ∈ S(E*)` satisfies `ε ≤ f x` lies in a closed ball `closedBall x₀ r₀`
with `0 < r₀ ≤ K` on which `ε / 2 ≤ f x`. -/
def HasHyperplaneUniformMazurIntersectionProperty : Prop :=
  ∀ ε > 0, ∀ M : ℝ, 1 ≤ M → ∃ K : ℝ, 0 < K ∧
    ∀ C : Set E, C.Nonempty → IsClosed C → Convex ℝ C → (∀ x ∈ C, ‖x‖ ≤ M) →
    ∀ f : StrongDual ℝ E, ‖f‖ = 1 → (∀ x ∈ C, ε ≤ f x) →
    ∃ x₀ : E, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ K ∧ C ⊆ closedBall x₀ r₀ ∧
      ∀ x ∈ closedBall x₀ r₀, ε / 2 ≤ f x

/-- `E*` is **uniformly weak-star denting (I)** if for every `ε > 0` there exists `α ∈ (0, 1)` such
that every `f ∈ S(E*)` admits `x ∈ S(E)` with `α < f x` and
`diam (weakStarUnitBallSlice E x α) < ε`. -/
def IsUniformlyWeakStarDentingSlice : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ α : ℝ, 0 < α ∧ α < 1 ∧
    ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
      ∃ x : E, ‖x‖ = 1 ∧ α < f x ∧ diam (weakStarUnitBallSlice E x α) < ε

/-- The weak-star slice exclusion set `F_ε`, consisting of all `f` in the dual closed unit ball
not belonging to any weak-star slice `weakStarUnitBallSlice E x α` (`‖x‖ = 1`, `0 < α < 1`) of
diameter strictly less than `ε`. -/
def weakStarSliceExclusionSet (ε : ℝ) : Set (StrongDual ℝ E) :=
  {f : StrongDual ℝ E | ‖f‖ ≤ 1 ∧ ¬ ∃ x : E, ∃ α : ℝ,
    ‖x‖ = 1 ∧ 0 < α ∧ α < 1 ∧ f ∈ weakStarUnitBallSlice E x α ∧
      diam (weakStarUnitBallSlice E x α) < ε}

variable {E}

/-- Definitional unfolding of `HasHyperplaneUniformMazurIntersectionProperty`. -/
theorem hasHyperplaneUniformMazurIntersectionProperty_def :
    HasHyperplaneUniformMazurIntersectionProperty E =
      (∀ ε > 0, ∀ M : ℝ, 1 ≤ M → ∃ K : ℝ, 0 < K ∧
        ∀ C : Set E, C.Nonempty → IsClosed C → Convex ℝ C → (∀ x ∈ C, ‖x‖ ≤ M) →
        ∀ f : StrongDual ℝ E, ‖f‖ = 1 → (∀ x ∈ C, ε ≤ f x) →
        ∃ x₀ : E, ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ K ∧ C ⊆ closedBall x₀ r₀ ∧
          ∀ x ∈ closedBall x₀ r₀, ε / 2 ≤ f x) := by
  rfl

/-- Definitional unfolding of `IsUniformlyWeakStarDentingSlice`. -/
theorem isUniformlyWeakStarDentingSlice_def :
    IsUniformlyWeakStarDentingSlice E =
      (∀ ε : ℝ, 0 < ε → ∃ α : ℝ, 0 < α ∧ α < 1 ∧
        ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
          ∃ x : E, ‖x‖ = 1 ∧ α < f x ∧ diam (weakStarUnitBallSlice E x α) < ε) := by
  rfl

/-- Definitional unfolding of `weakStarSliceExclusionSet`. -/
theorem weakStarSliceExclusionSet_def (ε : ℝ) :
    weakStarSliceExclusionSet E ε =
      {f : StrongDual ℝ E | ‖f‖ ≤ 1 ∧ ¬ ∃ x : E, ∃ α : ℝ,
        ‖x‖ = 1 ∧ 0 < α ∧ α < 1 ∧ f ∈ weakStarUnitBallSlice E x α ∧
          diam (weakStarUnitBallSlice E x α) < ε} := by
  rfl

@[simp]
theorem mem_weakStarSliceExclusionSet_iff {ε : ℝ} {f : StrongDual ℝ E} :
    f ∈ weakStarSliceExclusionSet E ε ↔
      ‖f‖ ≤ 1 ∧ ¬ ∃ x : E, ∃ α : ℝ,
        ‖x‖ = 1 ∧ 0 < α ∧ α < 1 ∧ f ∈ weakStarUnitBallSlice E x α ∧
          diam (weakStarUnitBallSlice E x α) < ε := by
  rw [weakStarSliceExclusionSet_def]
  rfl

/-- Larger diameter thresholds yield smaller weak-star slice exclusion sets. -/
theorem weakStarSliceExclusionSet_antitone : Antitone (weakStarSliceExclusionSet E) := by
  intro ε₁ ε₂ hε f hf
  rw [mem_weakStarSliceExclusionSet_iff] at hf ⊢
  exact ⟨hf.1, fun ⟨x, α, hx, hα0, hα1, hfS, hdiam⟩ ↦
    hf.2 ⟨x, α, hx, hα0, hα1, hfS, hdiam.trans_le hε⟩⟩

@[simp]
theorem hasHyperplaneUniformMazurIntersectionProperty_of_subsingleton [Subsingleton E] :
    HasHyperplaneUniformMazurIntersectionProperty E := by
  rw [hasHyperplaneUniformMazurIntersectionProperty_def]
  intro _ _ _ _
  refine ⟨1, zero_lt_one, fun _ _ _ _ _ f hf _ ↦ ?_⟩
  have hf0 : f = 0 := by ext x; simp [Subsingleton.elim x 0]
  simp [hf0] at hf

@[simp]
theorem isUniformlyWeakStarDentingSlice_of_subsingleton [Subsingleton E] :
    IsUniformlyWeakStarDentingSlice E := by
  rw [isUniformlyWeakStarDentingSlice_def]
  refine fun _ _ ↦ ⟨1 / 2, by norm_num, by norm_num, fun f hf ↦ ?_⟩
  have hf0 : f = 0 := by ext y; simp [Subsingleton.elim y 0]
  simp [hf0] at hf

end Definitions

/-! ### H-UMIP Hierarchy and Isometric Invariance -/

section BasicImplications

private lemma isClosed_translate_neg {E : Type*} [SeminormedAddCommGroup E]
    {C : Set E} (hC : IsClosed C) (p : E) : IsClosed ((fun y ↦ -p + y) '' C) := by
  have heq : (fun y ↦ -p + y) '' C = (fun z ↦ p + z) ⁻¹' C := by
    ext z
    exact ⟨fun ⟨y, hy, hyz⟩ ↦ by simpa [← hyz] using hy, fun hz ↦ ⟨p + z, hz, by simp⟩⟩
  rw [heq]
  exact hC.preimage (continuous_const.add continuous_id)

private lemma exists_strongDual_norm_eq_one_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {D : Set E} (hDne : D.Nonempty) (hDcv : Convex ℝ D) {r : ℝ} (hr : 0 < r)
    (hDr : ∀ z ∈ D, r ≤ ‖z‖) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ ∀ z ∈ D, r ≤ f z := by
  have hdisj : Disjoint (ball (0 : E) r) D :=
    disjoint_left.mpr fun z hz hzD ↦ not_le_of_gt (mem_ball_zero_iff.mp hz) (hDr z hzD)
  obtain ⟨f₀, u, hf₀ball, hf₀D⟩ :=
    geometric_hahn_banach_open (convex_ball 0 r) isOpen_ball hDcv hdisj
  obtain ⟨z₀, hz₀⟩ := hDne
  have hu_pos : 0 < u := by simpa using hf₀ball 0 (mem_ball_self hr)
  have hf₀ne : f₀ ≠ 0 := fun h0 ↦ by
    have := hf₀D z₀ hz₀
    simp only [h0, zero_apply] at this
    linarith
  have hf₀_pos : 0 < ‖f₀‖ := lt_of_le_of_ne (norm_nonneg _) fun h ↦ hf₀ne <| by
    ext z; simpa [← h] using f₀.le_opNorm z
  have hru : r * ‖f₀‖ ≤ u := by
    by_contra! hlt
    set s : ℝ := (u / ‖f₀‖ + r) / 2
    have hlt_div : u / ‖f₀‖ < r := (div_lt_iff₀ hf₀_pos).mpr hlt
    have hs_lt : s < r := by dsimp [s]; linarith
    have hs_nonneg : 0 ≤ s := by dsimp [s]; positivity
    have hle := StrongDual.re_apply_add_mul_norm_le (f := f₀) (x := 0) hs_nonneg
      fun y hy ↦ (hf₀ball y (closedBall_subset_ball hs_lt hy)).le
    simp only [map_zero, zero_add] at hle
    have hlt2 : u < s * ‖f₀‖ := (div_lt_iff₀ hf₀_pos).mp (by dsimp [s]; linarith)
    linarith
  refine ⟨‖f₀‖⁻¹ • f₀, ?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf₀_pos.le), inv_mul_cancel₀ hf₀_pos.ne']
  · simp only [smul_apply, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hf₀_pos]
    exact hru.trans (hf₀D z hz)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- H-UMIP implies H-MIP. -/
theorem HasHyperplaneUniformMazurIntersectionProperty.hasHyperplaneMazurIntersectionProperty
    (h : HasHyperplaneUniformMazurIntersectionProperty E) :
    HasHyperplaneMazurIntersectionProperty E := by
  rw [hasHyperplaneUniformMazurIntersectionProperty_def] at h
  rw [hasHyperplaneMazurIntersectionProperty_def]
  intro C hne hcl hbd hcv f hf ⟨m, hm, hmC⟩
  obtain ⟨R, hR⟩ := hbd.exists_norm_le
  obtain ⟨K, -, hHUMIP⟩ := h m hm (max 1 R) (le_max_left 1 R)
  obtain ⟨x₀, r₀, hr₀, -, hCB, hB⟩ :=
    hHUMIP C hne hcl hcv (fun x hx ↦ (hR x hx).trans (le_max_right 1 R)) f hf hmC
  exact ⟨x₀, r₀, hr₀, hCB, m / 2, half_pos hm, hB⟩

/-- H-UMIP implies UMIP. -/
theorem HasHyperplaneUniformMazurIntersectionProperty.hasUniformMazurIntersectionProperty
    (h : HasHyperplaneUniformMazurIntersectionProperty E) :
    HasUniformMazurIntersectionProperty E := by
  rw [hasHyperplaneUniformMazurIntersectionProperty_def] at h
  rw [hasUniformMazurIntersectionProperty_def]
  intro ε hε
  obtain ⟨K₁, hK₁, hHUMIP⟩ := h ε hε (max 1 (2 / ε + ε)) (le_max_left 1 _)
  refine ⟨max K₁ (1 / ε), lt_max_of_lt_left hK₁, fun C ⟨y₀, hy₀⟩ hcl hbd hcv hdiam p hp ↦ ?_⟩
  by_cases hfar : 1 / ε + ε / 2 ≤ dist p y₀
  · refine ⟨y₀, 1 / ε, by positivity, le_max_right _ _, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · exact mem_closedBall.mpr ((dist_le_diam_of_mem hbd hy hy₀).trans hdiam.le)
    · rw [mem_closedBall] at hy; linarith [dist_triangle p y y₀]
  · push Not at hfar
    let D : Set E := (fun y ↦ -p + y) '' C
    have hDne : D.Nonempty := ⟨-p + y₀, y₀, hy₀, rfl⟩
    have hD_norm : ∀ z ∈ D, ε ≤ ‖z‖ ∧ ‖z‖ ≤ max 1 (2 / ε + ε) := by
      rintro z ⟨y, hy, rfl⟩
      have hnorm : ‖-p + y‖ = dist p y := by
        rw [dist_eq_norm, show -p + y = -(p - y) by abel, norm_neg]
      refine ⟨hnorm.symm ▸ hp y hy, ?_⟩
      have h1 : dist y p ≤ dist y y₀ + dist y₀ p := dist_triangle y y₀ p
      have h2 : dist y y₀ ≤ diam C := dist_le_diam_of_mem hbd hy hy₀
      have h3 : dist y₀ p = dist p y₀ := dist_comm _ _
      rw [hnorm, dist_comm p y]
      have h2ε : 1 / ε + 1 / ε = 2 / ε := by ring
      exact (by linarith : dist y p ≤ 2 / ε + ε).trans (le_max_right 1 _)
    obtain ⟨f, hf1, hfD⟩ :=
      exists_strongDual_norm_eq_one_le hDne (hcv.translate (-p)) hε fun z hz ↦ (hD_norm z hz).1
    obtain ⟨x₁, r₁, hr₁, hr₁K, hDB, hB⟩ := hHUMIP D hDne (isClosed_translate_neg hcl p)
      (hcv.translate (-p)) (fun z hz ↦ (hD_norm z hz).2) f hf1 hfD
    refine ⟨p + x₁, r₁, hr₁, hr₁K.trans (le_max_left _ _), fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · have := hDB ⟨y, hy, rfl⟩
      simpa [mem_closedBall, dist_eq_norm, add_comm, sub_eq_add_neg, add_assoc] using this
    · have hyB : -p + y ∈ closedBall x₁ r₁ := by
        simpa [mem_closedBall, dist_eq_norm, sub_eq_add_neg, add_comm, add_assoc] using hy
      have hbd_f : f (-p + y) ≤ ‖-p + y‖ :=
        (le_abs_self _).trans ((f.le_opNorm _).trans_eq (by rw [hf1, one_mul]))
      rw [dist_eq_norm, show p - y = -(-p + y) by abel, norm_neg]
      linarith [hB (-p + y) hyB]

end BasicImplications

section EquivTransfer

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

private lemma norm_comp_toContinuousLinearMap (e : E ≃ₗᵢ[ℝ] F) (f : StrongDual ℝ F) :
    ‖f.comp e.toContinuousLinearEquiv.toContinuousLinearMap‖ = ‖f‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x ↦ ?_
    simpa [e.norm_map] using f.le_opNorm (e x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
    simpa [e.symm.norm_map] using
      (f.comp e.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm (e.symm y)

private lemma hasHyperplaneUniformMazurIntersectionProperty_of_equiv (e : E ≃ₗᵢ[ℝ] F)
    (h : HasHyperplaneUniformMazurIntersectionProperty E) :
    HasHyperplaneUniformMazurIntersectionProperty F := by
  rw [hasHyperplaneUniformMazurIntersectionProperty_def] at h ⊢
  intro ε hε M hM
  obtain ⟨K, hK, hHU⟩ := h ε hε M hM
  refine ⟨K, hK, fun C ⟨y₀, hy₀⟩ hcl hcv hCM f hf hfC ↦ ?_⟩
  let f' : StrongDual ℝ E := f.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨x₀, r₀, hr₀, hr₀K, hsub, hB⟩ :=
    hHU (e ⁻¹' C) ⟨e.symm y₀, by simpa using hy₀⟩ (hcl.preimage e.continuous)
      (hcv.linear_preimage e.toLinearMap) (fun x hx ↦ by rw [← e.norm_map x]; exact hCM (e x) hx)
      f' ((norm_comp_toContinuousLinearMap e f).trans hf) (fun x hx ↦ hfC (e x) hx)
  refine ⟨e x₀, r₀, hr₀, hr₀K, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [mem_closedBall, ← e.symm.isometry.dist_eq, e.symm_apply_apply]
    exact hsub (by simpa using hy)
  · have := hB (e.symm y) (by
      rw [mem_closedBall, ← e.isometry.dist_eq, e.apply_symm_apply]; exact mem_closedBall.mp hy)
    simpa [f'] using this

/-- The hyperplane uniform Mazur intersection property is invariant under linear isometric
equivalence. -/
theorem hasHyperplaneUniformMazurIntersectionProperty_congr_equiv (e : E ≃ₗᵢ[ℝ] F) :
    HasHyperplaneUniformMazurIntersectionProperty E ↔
      HasHyperplaneUniformMazurIntersectionProperty F :=
  ⟨hasHyperplaneUniformMazurIntersectionProperty_of_equiv e,
    hasHyperplaneUniformMazurIntersectionProperty_of_equiv e.symm⟩

end EquivTransfer

/-! ### Slice Widening, TFAE Equivalences (`thm5`), and Modulus Bounds (`ob1`) -/

section HyperplaneUMIP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_norm_eq_one_lt_of_lt_one {f : StrongDual ℝ E} (hf : ‖f‖ = 1) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) : ∃ x : E, ‖x‖ = 1 ∧ α < f x := by
  obtain ⟨v, hv⟩ := f.exists_mul_norm_lt_re_apply hα0 (hf ▸ hα1)
  simp only [RCLike.re_to_real] at hv
  have hvne : v ≠ 0 := by rintro rfl; simp only [norm_zero, mul_zero, map_zero] at hv; linarith
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
  · rw [map_smul, smul_eq_mul, inv_mul_eq_div, lt_div_iff₀ hvpos]; linarith

private lemma exists_strongDual_norm_eq_one [Nontrivial E] : ∃ f : StrongDual ℝ E, ‖f‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  obtain ⟨f, hf⟩ := unitSupportSet_nonempty hx
  exact ⟨f, (mem_unitSupportSet_iff.mp hf).1⟩

private lemma nontrivial_of_two_le_rank {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hrank : 2 ≤ Module.rank ℝ F) : Nontrivial F := by
  rw [nontrivial_iff_exists_ne 0]
  by_contra! hsub
  have hss : Subsingleton F := ⟨fun a b ↦ by rw [hsub a, hsub b]⟩
  have hrank0 : Module.rank ℝ F = 0 := by let _ := hss; exact rank_subsingleton' ℝ F
  rw [hrank0] at hrank; norm_num at hrank

private lemma dualDentingModulusAt_bddAbove (f : StrongDual ℝ E) {t : ℝ} (ht : 0 ≤ t)
    (hf : ‖f‖ ≤ 1) :
    BddAbove {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = dualDentingModulusAtVec f x t} :=
  ⟨t / 4, fun _ ⟨x, _, hr⟩ ↦ hr ▸ dualDentingModulusAtVec_le_div_four hf x ht⟩

private lemma exists_norm_one_pos_of_lt_dualDentingModulusAt [Nontrivial E] {f : StrongDual ℝ E}
    (hf : ‖f‖ = 1) {t r : ℝ} (ht0 : 0 < t) (ht2 : t < 2) (hr0 : 0 ≤ r)
    (hr : r < dualDentingModulusAt f t) :
    ∃ x : E, ‖x‖ = 1 ∧ 0 < f x ∧ r < dualDentingModulusAtVec f x t := by
  obtain ⟨x₀, hx₀⟩ := exists_norm_eq E zero_le_one
  rw [dualDentingModulusAt_def] at hr
  have hne : {r : ℝ | ∃ x : E, ‖x‖ = 1 ∧ r = dualDentingModulusAtVec f x t}.Nonempty :=
    ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hs₁⟩ := exists_lt_of_lt_csSup hne hr
  have hs₁_pos : 0 < dualDentingModulusAtVec f x₁ t := hr0.trans_lt hs₁
  have hfx₁_ne : f x₁ ≠ 0 := fun h0 ↦ by
    have hker : ((-(t / 4)) • f) x₁ = 0 := by
      rw [smul_apply, smul_eq_mul, h0, mul_zero]
    have hnorm_h : t / 4 ≤ ‖(-(t / 4)) • f‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), hf, mul_one]
    have hle : dualDentingModulusAtVec f x₁ t ≤ ‖f + (-(t / 4)) • f‖ - 1 := by
      rw [dualDentingModulusAtVec_def]
      refine csInf_le ⟨-1, fun _ ⟨h, _, _, hr'⟩ ↦ by rw [hr']; linarith [norm_nonneg (f + h)]⟩
        ⟨(-(t / 4)) • f, hker, hnorm_h, rfl⟩
    rw [show f + (-(t / 4)) • f = (1 - t / 4) • f by module,
      norm_smul, Real.norm_of_nonneg (by linarith), hf, mul_one] at hle
    linarith
  set x : E := if 0 < f x₁ then x₁ else -x₁
  have hx : ‖x‖ = 1 := by dsimp [x]; split_ifs <;> simp [hx₁]
  have hfx : 0 < f x := by
    dsimp [x]; split_ifs with h
    · exact h
    · simp only [map_neg, Left.neg_pos_iff]; exact lt_of_le_of_ne (not_lt.mp h) hfx₁_ne
  exact ⟨x, hx, hfx, by dsimp [x]; split_ifs <;> simpa using hs₁⟩

private lemma not_diam_weakStarUnitBallSlice_lt_of_nonpos {x : E} (hx : ‖x‖ = 1) {α ε : ℝ}
    (hα : α ≤ 0) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ¬ diam (weakStarUnitBallSlice E x α) < ε := fun hdiam ↦ by
  have hdiam0 := (diam_mono (weakStarUnitBallSlice_mono x hα)
    (isBounded_weakStarUnitBallSlice x α)).trans_lt hdiam
  linarith [le_one_sub_of_diam_weakStarUnitBallSlice_lt hx hε0 le_rfl zero_lt_one hdiam0]

private lemma subset_closedBall_sub_of_thickening [Nontrivial E] {C : Set E} {x₀ : E} {R r : ℝ}
    (hr : 0 ≤ r)
    (hsub : {z : E | ∃ y ∈ C, ∃ w : E, ‖w‖ ≤ r ∧ z = y + w} ⊆ closedBall x₀ R) :
    C ⊆ closedBall x₀ (R - r) := by
  intro y hyC
  rw [mem_closedBall, dist_eq_norm]
  by_cases hyx : y = x₀
  · obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
    have hru : y + r • u ∈ closedBall x₀ R :=
      hsub ⟨y, hyC, r • u, by rw [norm_smul, Real.norm_of_nonneg hr, hu, mul_one], rfl⟩
    rw [hyx, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr, hu, mul_one] at hru
    rw [hyx, sub_self, norm_zero]; linarith
  · have hpos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyx)
    set w : E := (r / ‖y - x₀‖) • (y - x₀)
    have hwn : ‖w‖ ≤ r := by
      dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    have hmem := mem_closedBall.mp (hsub ⟨y, hyC, w, hwn, rfl⟩)
    rw [dist_eq_norm, show y + w - x₀ = (1 + r / ‖y - x₀‖) • (y - x₀) by dsimp [w]; module,
      norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hpos.ne'] at hmem
    linarith

/-- **Simultaneous gap-widening for uniform weak-star slice denting.** If
`IsUniformlyWeakStarDentingSlice E`, then for every `ε > 0` there exist `0 < β < α < 1` such that
every `f ∈ S(E*)` admits `x ∈ S(E)` with `diam (weakStarUnitBallSlice E x β) < ε` and `α < f x`. -/
theorem exists_beta_lt_alpha_of_isUniformlyWeakStarDentingSlice
    (h : IsUniformlyWeakStarDentingSlice E) {ε : ℝ} (hε : 0 < ε) :
    ∃ α β : ℝ, 0 < β ∧ β < α ∧ α < 1 ∧
      ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
        ∃ x : E, ‖x‖ = 1 ∧ diam (weakStarUnitBallSlice E x β) < ε ∧ α < f x := by
  rw [isUniformlyWeakStarDentingSlice_def] at h
  obtain ⟨α, hα0, hα1, hslice⟩ := h (ε / 2) (half_pos hε)
  set lo : ℝ := max 0 (2 * α - 1)
  have hlo_lt : lo < α := max_lt hα0 (by linarith)
  set β : ℝ := (lo + α) / 2
  have hβ0 : 0 < β := by dsimp [β]; linarith [le_max_left 0 (2 * α - 1)]
  have hβα : β < α := by dsimp [β]; linarith
  have h2α : 2 * α - 1 < β := by dsimp [β]; linarith [le_max_right (0 : ℝ) (2 * α - 1)]
  have hrat : (1 - β) / (1 - α) < 2 := (div_lt_iff₀ (sub_pos.mpr hα1)).mpr (by linarith)
  refine ⟨α, β, hβ0, hβα, hα1, fun f hf ↦ ?_⟩
  obtain ⟨x, hx, hfx, hdiam⟩ := hslice f hf
  have hle := diam_weakStarUnitBallSlice_le_ratio hx hβα.le hα1
  have hlt : ((1 - β) / (1 - α)) * diam (weakStarUnitBallSlice E x α) < 2 * (ε / 2) := by
    by_cases hdz : diam (weakStarUnitBallSlice E x α) = 0
    · rw [hdz, mul_zero]; positivity
    · have hdp : 0 < diam (weakStarUnitBallSlice E x α) :=
        lt_of_le_of_ne diam_nonneg (Ne.symm hdz)
      exact mul_lt_mul' hrat.le hdiam diam_nonneg zero_lt_two
  exact ⟨x, hx, hle.trans_lt (hlt.trans_eq (by ring)), hfx⟩

/-- **Uniform slice widening.** If `IsUniformlyWeakStarDentingSlice E`, then for every `ε > 0` and
`1 ≤ c` there exists `γ ∈ (0, 1)` with `0 < 1 - c * (1 - γ)` such that every `f ∈ S(E*)` admits
`x ∈ S(E)` with `γ < f x` and `diam (weakStarUnitBallSlice E x (1 - c * (1 - γ))) < ε`. -/
theorem isUniformlyWeakStarDentingSlice_widen (h : IsUniformlyWeakStarDentingSlice E)
    {ε c : ℝ} (hε : 0 < ε) (hc : 1 ≤ c) :
    ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < 1 - c * (1 - γ) ∧
      ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
        ∃ x : E, ‖x‖ = 1 ∧ γ < f x ∧
          diam (weakStarUnitBallSlice E x (1 - c * (1 - γ))) < ε := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  by_cases hnt : Nontrivial E
  · set δ₁ : ℝ := min (ε / c) (1 / (2 * c))
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (by positivity)
    rw [isUniformlyWeakStarDentingSlice_def] at h
    obtain ⟨γ, hγ0, hγ1, hslice⟩ := h δ₁ hδ₁_pos
    obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one (E := E)
    obtain ⟨x₀, hx₀, _, hdiam₀⟩ := hslice f₀ hf₀
    have hγ_ge : 1 - δ₁ ≤ γ :=
      le_one_sub_of_diam_weakStarUnitBallSlice_lt hx₀ hδ₁_pos hγ0.le hγ1 hdiam₀
    have hη_pos : 0 < 1 - c * (1 - γ) := by
      have h1 : c * (1 - γ) ≤ c * (1 / (2 * c)) :=
        mul_le_mul_of_nonneg_left ((by linarith : 1 - γ ≤ δ₁).trans (min_le_right _ _)) hc_pos.le
      have h2 : c * (1 / (2 * c)) = 1 / 2 := by field_simp [hc_pos.ne']
      linarith
    refine ⟨γ, hγ0, hγ1, hη_pos, fun f hf ↦ ?_⟩
    obtain ⟨x, hx, hfx, hdiam⟩ := hslice f hf
    refine ⟨x, hx, hfx, (diam_weakStarUnitBallSlice_le_mul_of_one_sub hx hγ1 hc).trans_lt ?_⟩
    exact (mul_lt_mul_of_pos_left hdiam hc_pos).trans_le <|
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hc_pos.le).trans_eq
        (mul_div_cancel₀ _ hc_pos.ne')
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    set γ : ℝ := 1 - 1 / (2 * c)
    have h2c : 0 < 1 / (2 * c) := by positivity
    have hle_half : 1 / (2 * c) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    refine ⟨γ, by dsimp [γ]; linarith, by dsimp [γ]; linarith, ?_, fun f hf ↦ ?_⟩
    · have : c * (1 - γ) = 1 / 2 := by dsimp [γ]; field_simp [hc_pos.ne']; ring
      linarith
    · have hf0 : f = 0 := by ext y; simp [Subsingleton.elim y 0]
      simp [hf0] at hf

private lemma le_one_sub_norm_add_div_two_of_exclusion {ε r : ℝ}
    (hF : ∀ h ∈ weakStarSliceExclusionSet E (ε / 2), ‖h‖ ≤ 1 - r)
    {f g : StrongDual ℝ E} (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hfg : ε ≤ ‖f - g‖) :
    r ≤ 1 - ‖f + g‖ / 2 := by
  by_contra! hgt
  set m : StrongDual ℝ E := (1 / 2 : ℝ) • (f + g)
  have hm_norm : ‖m‖ = ‖f + g‖ / 2 := by
    dsimp [m]; rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; ring
  have hm_le1 : ‖m‖ ≤ 1 := by rw [hm_norm]; linarith [norm_add_le f g]
  have hm_notF : m ∉ weakStarSliceExclusionSet E (ε / 2) := fun hmF ↦ by
    linarith [hF m hmF, hm_norm]
  rw [mem_weakStarSliceExclusionSet_iff, not_and_or] at hm_notF
  obtain ⟨x, α, _, _, _, hmS, hdiam⟩ := not_not.mp (hm_notF.resolve_left (not_not.mpr hm_le1))
  have hm_gt : α < (f x + g x) / 2 := by
    have := (mem_weakStarUnitBallSlice_iff.mp hmS).2
    dsimp [m] at this
    simp only [smul_apply, add_apply, smul_eq_mul] at this
    linarith
  rcases lt_or_ge α (f x) with hfx | hfx
  · have hd := (dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x α)
      (mem_weakStarUnitBallSlice_iff.mpr ⟨hf.le, hfx⟩) hmS).trans_lt hdiam
    rw [dist_eq_norm, show f - m = (1 / 2 : ℝ) • (f - g) by dsimp [m]; module, norm_smul,
      Real.norm_of_nonneg (by norm_num)] at hd
    linarith
  · have hgx : α < g x := by linarith
    have hd := (dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x α)
      (mem_weakStarUnitBallSlice_iff.mpr ⟨hg.le, hgx⟩) hmS).trans_lt hdiam
    rw [dist_eq_norm, show g - m = (-(1 / 2 : ℝ)) • (f - g) by dsimp [m]; module, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)] at hd
    linarith

private lemma isUniformlyWeakStarDentingSlice_of_uniformConvexSpace_strongDual [CompleteSpace E]
    [UniformConvexSpace (StrongDual ℝ E)] : IsUniformlyWeakStarDentingSlice E := by
  by_cases hnt : Nontrivial E
  · have : Nontrivial (StrongDual ℝ E) := by
      obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one (E := E)
      exact ⟨⟨f₀, 0, fun h ↦ by simp [h] at hf₀⟩⟩
    have hsurj : Function.Surjective (inclusionInDoubleDual ℝ E) :=
      TauCeti.surjective_inclusionInDoubleDual_of_strongDual
        (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (E := StrongDual ℝ E))
    rw [isUniformlyWeakStarDentingSlice_def]
    intro ε hε
    set ε₁ : ℝ := min ε (1 / 2)
    have hε₁_pos : 0 < ε₁ := lt_min hε (by norm_num)
    set δ : ℝ := TauCeti.modulusOfConvexity (StrongDual ℝ E) (ε₁ / 2)
    have hδ_pos : 0 < δ := TauCeti.modulusOfConvexity_pos (StrongDual ℝ E) (half_pos hε₁_pos)
    have hδ_le : δ ≤ 1 / 8 :=
      (modulusOfConvexity_le_half (E := StrongDual ℝ E) (by positivity)).trans
        (by linarith [min_le_right ε (1 / 2)])
    refine ⟨1 - 2 * δ, by linarith, by linarith, fun f hf ↦ ?_⟩
    obtain ⟨Φ, hΦ⟩ := unitSupportSet_nonempty hf
    rw [mem_unitSupportSet_iff] at hΦ
    obtain ⟨x, hxΦ⟩ := hsurj Φ
    have hx1 : ‖x‖ = 1 := by
      rw [← (inclusionInDoubleDualLi ℝ (E := E)).norm_map x]
      exact hxΦ.symm ▸ hΦ.1
    have hfx1 : f x = 1 := by change inclusionInDoubleDual ℝ E x f = 1; rw [hxΦ, hΦ.2]
    have hf_supp : f ∈ unitSupportSet E x := mem_unitSupportSet_iff.mpr ⟨hf, hfx1⟩
    exact ⟨x, hx1, by linarith, (diam_weakStarUnitBallSlice_lt_of_modulusOfConvexity inferInstance
      hx1 hf_supp hε₁_pos).trans_le (min_le_left _ _)⟩
  · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
    exact isUniformlyWeakStarDentingSlice_of_subsingleton

private lemma hasHyperplaneUMIP_of_isUniformlyWeakStarDentingSlice
    (h : IsUniformlyWeakStarDentingSlice E) :
    HasHyperplaneUniformMazurIntersectionProperty E := by
  rw [hasHyperplaneUniformMazurIntersectionProperty_def]
  intro ε hε M hM
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  set M₁ : ℝ := M + 3 * ε / 4
  have hM₁_pos : 0 < M₁ := by dsimp [M₁]; linarith
  set c : ℝ := max 1 (5 * M₁ / ε)
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := zero_lt_one.trans_le hc1
  obtain ⟨γ, _, hγ1, hη_pos, hslice⟩ :=
    isUniformlyWeakStarDentingSlice_widen h (div_pos hε (by positivity : 0 < 4 * M₁)) hc1
  set η : ℝ := 1 - c * (1 - γ)
  have hη1 : η < 1 := by dsimp [η]; nlinarith
  set lam : ℝ := M₁ / (1 - η)
  have hlam_gt : M₁ < lam := (lt_div_iff₀ (sub_pos.mpr hη1)).mpr (by nlinarith)
  refine ⟨lam, by linarith, fun C _ _ _ hCM f hf hfC ↦ ?_⟩
  obtain ⟨x, hx, hfx, hdiam_η⟩ := hslice f hf
  have hη_le_γ : η ≤ γ := by dsimp [η]; nlinarith
  have hfS : f ∈ weakStarUnitBallSlice E x η :=
    mem_weakStarUnitBallSlice_iff.mpr ⟨hf.le, hη_le_γ.trans_lt hfx⟩
  set D : Set E := {z : E | ∃ y ∈ C, ∃ w : E, ‖w‖ ≤ 3 * ε / 4 ∧ z = y + w}
  have hD_bound : ∀ z ∈ D, ε / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ M₁ := by
    rintro z ⟨y, hyC, w, hw, rfl⟩
    have hfw : -(3 * ε / 4) ≤ f w :=
      (neg_le_neg ((f.le_opNorm w).trans (by rw [hf, one_mul]; exact hw))).trans (neg_abs_le _)
    have hfz : ε / 4 ≤ f (y + w) := by rw [map_add]; linarith [hfC y hyC]
    exact ⟨hfz.trans ((le_abs_self _).trans ((f.le_opNorm _).trans_eq (by rw [hf, one_mul]))),
      (norm_add_le y w).trans (by dsimp [M₁]; linarith [hCM y hyC])⟩
  have hD_slice : ∀ g ∈ weakStarUnitBallSlice E x η, ∀ z ∈ D, 0 ≤ g z := by
    rintro g hgS z ⟨y, hyC, w, hw, rfl⟩
    have hfg : ‖f - g‖ < ε / (4 * M₁) := by
      rw [← dist_eq_norm]
      exact (dist_le_diam_of_mem (isBounded_weakStarUnitBallSlice x η) hfS hgS).trans_lt hdiam_η
    have hfw : -(3 * ε / 4) ≤ f w :=
      (neg_le_neg ((f.le_opNorm w).trans (by rw [hf, one_mul]; exact hw))).trans (neg_abs_le _)
    have hfz : ε / 4 ≤ f (y + w) := by rw [map_add]; linarith [hfC y hyC]
    have hzn : ‖y + w‖ ≤ M₁ := (norm_add_le y w).trans (by dsimp [M₁]; linarith [hCM y hyC])
    have hdiff : |f (y + w) - g (y + w)| ≤ ε / 4 := by
      calc |f (y + w) - g (y + w)| = |(f - g) (y + w)| := rfl
        _ ≤ ‖f - g‖ * ‖y + w‖ := (f - g).le_opNorm _
        _ ≤ (ε / (4 * M₁)) * M₁ := mul_le_mul hfg.le hzn (norm_nonneg _) (by positivity)
        _ = ε / 4 := by field_simp [hM₁_pos.ne']
    linarith [(abs_le.mp hdiff).2]
  have : Nontrivial E := ⟨⟨x, 0, fun h0 ↦ by simp [h0] at hx⟩⟩
  have hD_ball := subset_closedBall_of_weakStarUnitBallSlice_subset hx hη_pos.le hη1
    (by positivity : 0 < ε / 4) hD_bound hD_slice
  have hC_sub : C ⊆ closedBall (lam • x) (lam - 3 * ε / 4) :=
    (subset_closedBall_sub_of_thickening (by positivity : 0 ≤ 3 * ε / 4) hD_ball).trans
      (closedBall_subset_closedBall (by
        have : 0 ≤ ε / 4 * (1 - η) / (1 + η) := by positivity
        linarith))
  refine ⟨lam • x, lam - 3 * ε / 4, by dsimp [M₁] at hlam_gt; linarith, by linarith, hC_sub,
    fun w hw ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hw
  have hfw_sub : f (lam • x - w) ≤ lam - 3 * ε / 4 :=
    (le_abs_self _).trans (((f.le_opNorm _).trans_eq (by rw [hf, one_mul])).trans hw)
  rw [map_sub, map_smul, smul_eq_mul] at hfw_sub
  have hlam_eq : lam * (1 - γ) = M₁ / c := by
    dsimp [lam, η]; field_simp [(by linarith : (1 - γ) ≠ 0), hc_pos.ne']; ring
  have hMc : M₁ / c ≤ ε / 5 := by
    rw [div_le_iff₀ hc_pos]
    have h1 := mul_le_mul_of_nonneg_right (le_max_right 1 (5 * M₁ / ε)) hε.le
    rw [div_mul_cancel₀ _ hε.ne'] at h1
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hprod : lam * (1 - f x) < ε / 5 := by nlinarith
  linarith

private lemma norm_sub_le_of_mem_weakStarSlice {h g : StrongDual ℝ E} {x₀ z₀ : E}
    {r₀ η α' : ℝ} (hη_pos : 0 < η) (hη_16 : η ≤ 1 / 16) (hh1 : ‖h‖ = 1)
    (hx₀_pos : 0 < ‖x₀‖) (hz₀_def : z₀ = ‖x₀‖⁻¹ • x₀) (hz₀1 : ‖z₀‖ = 1)
    (h1_sub_hz₀ : 1 - h z₀ ≤ 4 * η)
    (hA_sub : {x : E | ‖x‖ ≤ 1 ∧ η ≤ h x} ⊆ closedBall x₀ r₀)
    (hα'_gt_r : r₀ / ‖x₀‖ < α') (hα'_gt_h : h z₀ * (1 - η) < α')
    (hgS : g ∈ weakStarUnitBallSlice E z₀ α') :
    ‖g - h‖ ≤ 14 * η := by
  have hhz₀_34 : 3 / 4 ≤ h z₀ := by linarith
  rw [mem_weakStarUnitBallSlice_iff] at hgS
  have hg_r : r₀ < g x₀ := by
    have h2 := (div_lt_iff₀ hx₀_pos).mp (hα'_gt_r.trans hgS.2)
    rw [hz₀_def, map_smul, smul_eq_mul] at h2
    rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ hx₀_pos.ne', one_mul] at h2
  have hg_pos_A : ∀ y ∈ {x : E | ‖x‖ ≤ 1 ∧ η ≤ h x}, 0 < g y := fun y hyA ↦ by
    have hy_ball := mem_closedBall.mp (hA_sub hyA)
    rw [dist_eq_norm, norm_sub_rev] at hy_ball
    have hg_sub : g (x₀ - y) ≤ r₀ :=
      (le_abs_self _).trans (((g.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) hgS.1)).trans hy_ball)
    rw [map_sub] at hg_sub; linarith
  have hgz₀_le1 : g z₀ ≤ 1 :=
    (le_abs_self _).trans ((g.le_opNorm z₀).trans (by rw [hz₀1, mul_one]; exact hgS.1))
  have hgz₀_diff : |g z₀ - h z₀| ≤ 4 * η := by
    have hgz₀_gt : h z₀ * (1 - η) < g z₀ := hα'_gt_h.trans hgS.2
    have hhz₀_le1 : h z₀ ≤ 1 :=
      (le_abs_self _).trans ((h.le_opNorm z₀).trans_eq (by rw [hh1, hz₀1, mul_one]))
    exact abs_le.mpr ⟨by nlinarith, by linarith⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  by_cases hu0 : ‖u‖ = 0
  · simp [norm_eq_zero.mp hu0]
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
  set u₁ : E := ‖u‖⁻¹ • u
  have hu₁ : ‖u₁‖ = 1 := by
    dsimp [u₁]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
      inv_mul_cancel₀ hu_pos.ne']
  have hhu₁_abs : |h u₁| ≤ 1 := (h.le_opNorm u₁).trans_eq (by rw [hh1, hu₁, mul_one])
  set c₀ : ℝ := h u₁ / h z₀
  have hc₀_abs : |c₀| ≤ 4 / 3 := by
    dsimp [c₀]; rw [abs_div, abs_of_pos (by linarith : 0 < h z₀)]
    exact (div_le_iff₀ (by linarith : 0 < h z₀)).mpr (by linarith)
  set w : E := u₁ - c₀ • z₀
  have hhw : h w = 0 := by
    simp only [w, map_sub, map_smul, smul_eq_mul]
    dsimp [c₀]; rw [div_mul_cancel₀ _ (by linarith : h z₀ ≠ 0), sub_self]
  have hwn : ‖w‖ ≤ 3 :=
    (norm_sub_le u₁ (c₀ • z₀)).trans
      (by rw [hu₁, norm_smul, Real.norm_eq_abs, hz₀1, mul_one]; linarith)
  have hw_mem : ∀ s : ℝ, |s| = 1 / 4 →
      (2 * η) • z₀ + s • w ∈ {x : E | ‖x‖ ≤ 1 ∧ η ≤ h x} := fun s hs ↦ by
    refine ⟨?_, ?_⟩
    · have htri := norm_add_le ((2 * η) • z₀) (s • w)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, hs,
        hz₀1, mul_one] at htri
      linarith
    · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hhw, mul_zero, add_zero]
      nlinarith
  have hgw_pos := hg_pos_A _ (hw_mem (-(1 / 4 : ℝ)) (by norm_num))
  have hgw_neg := hg_pos_A _ (hw_mem (1 / 4 : ℝ) (by norm_num))
  simp only [map_add, map_smul, smul_eq_mul] at hgw_pos hgw_neg
  have hgw_abs : |g w| ≤ 8 * η := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hu₁_bound : ‖(g - h) u₁‖ ≤ 14 * η := by
    rw [Real.norm_eq_abs, sub_apply]
    have hu_eq : u₁ = w + c₀ • z₀ := by simp only [w]; abel
    have heq : g u₁ - h u₁ = g w + c₀ * (g z₀ - h z₀) := by
      conv_lhs => rw [hu_eq]
      rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hhw]; ring
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hprod : |c₀| * |g z₀ - h z₀| ≤ (4 / 3) * (4 * η) :=
      mul_le_mul hc₀_abs hgz₀_diff (abs_nonneg _) (by norm_num)
    linarith
  have hu_eq : u = ‖u‖ • u₁ := by
    dsimp [u₁]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
  conv_lhs => rw [hu_eq, map_smul, norm_smul, Real.norm_of_nonneg hu_pos.le]
  nlinarith

private lemma exclusion_of_hasHyperplaneUMIP
    (hHUMIP : HasHyperplaneUniformMazurIntersectionProperty E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ weakStarSliceExclusionSet E ε, ‖f‖ ≤ 1 - δ := by
  set η : ℝ := min (1 / 16) (ε / 29)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_16 : η ≤ 1 / 16 := min_le_left _ _
  obtain ⟨K, hK_pos, hK⟩ :=
    hasHyperplaneUniformMazurIntersectionProperty_def.mp hHUMIP η hη_pos 1 le_rfl
  set g₀ : ℝ := min η ((η / 2) / (K + 2 * η))
  have hg₀_pos : 0 < g₀ := lt_min hη_pos (div_pos (half_pos hη_pos) (by positivity))
  set δ : ℝ := g₀ / 8
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : δ < 1 / 2 := by
    have : g₀ ≤ 1 / 16 := (min_le_left _ _).trans hη_16
    dsimp [δ]; linarith
  refine ⟨δ, hδ_pos, fun f hfF ↦ ?_⟩
  by_contra! hfnorm
  obtain ⟨hf_le1, hno_slice⟩ := mem_weakStarSliceExclusionSet_iff.mp hfF
  have hf_pos : 0 < ‖f‖ := by linarith
  set h : StrongDual ℝ E := ‖f‖⁻¹ • f
  have hh1 : ‖h‖ = 1 := by
    dsimp [h]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
      inv_mul_cancel₀ hf_pos.ne']
  obtain ⟨v, hv1, hv_gt⟩ :=
    exists_norm_eq_one_lt_of_lt_one hh1 (by linarith) (by linarith : 1 - η < 1)
  set A : Set E := {x : E | ‖x‖ ≤ 1 ∧ η ≤ h x}
  have hvA : v ∈ A := ⟨hv1.le, by linarith⟩
  have h2ηvA : (2 * η) • v ∈ A := by
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity), hv1, mul_one]; linarith
    · rw [map_smul, smul_eq_mul]; nlinarith
  have hA_cl : IsClosed A :=
    (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const h.continuous)
  have hA_conv : Convex ℝ A := by
    convert (convex_closedBall (0 : E) 1).inter (convex_halfSpace_ge h.toLinearMap.isLinear η)
      using 1
    ext x; simp [A]
  obtain ⟨x₀, r₀, hr₀_pos, hr₀_le_K, hA_sub, hball_ge⟩ :=
    hK A ⟨v, hvA⟩ hA_cl hA_conv (fun _ hx ↦ hx.1) h hh1 (fun _ hx ↦ hx.2)
  have hx₀_le : ‖x₀‖ ≤ r₀ + 2 * η := by
    have hd := mem_closedBall.mp (hA_sub h2ηvA)
    rw [dist_eq_norm, norm_sub_rev] at hd
    have h2n : ‖(2 * η) • v‖ = 2 * η := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hv1, mul_one]
    linarith [norm_sub_norm_le x₀ ((2 * η) • v)]
  have hr₀_ge : 7 / 16 ≤ r₀ := by
    have hd := dist_triangle v x₀ ((2 * η) • v)
    have hdv : dist v ((2 * η) • v) = 1 - 2 * η := by
      rw [dist_eq_norm, show v - (2 * η) • v = (1 - 2 * η) • v by module, norm_smul,
        Real.norm_of_nonneg (by linarith), hv1, mul_one]
    linarith [mem_closedBall.mp (hA_sub hvA),
      dist_comm x₀ ((2 * η) • v) ▸ mem_closedBall.mp (hA_sub h2ηvA)]
  have hhx₀_ge : r₀ + η / 2 ≤ h x₀ := by
    refine le_of_forall_pos_le_add fun μ hμ ↦ ?_
    set μ₁ : ℝ := min (μ / r₀) (1 / 2)
    have hμ₁_pos : 0 < μ₁ := lt_min (div_pos hμ hr₀_pos) (by norm_num)
    have hμ₁_half : μ₁ ≤ 1 / 2 := min_le_right _ _
    obtain ⟨w, hw1, hhw⟩ :=
      exists_norm_eq_one_lt_of_lt_one hh1 (by linarith) (by linarith : 1 - μ₁ < 1)
    have hw_ball : x₀ - r₀ • w ∈ closedBall x₀ r₀ := by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hr₀_pos.le, hw1, mul_one]
    have hge := hball_ge (x₀ - r₀ • w) hw_ball
    rw [map_sub, map_smul, smul_eq_mul] at hge
    have hrμ : r₀ * μ₁ ≤ μ :=
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hr₀_pos.le).trans_eq
        (mul_div_cancel₀ _ hr₀_pos.ne')
    nlinarith
  have hx₀_ge_h : h x₀ ≤ ‖x₀‖ :=
    (le_abs_self _).trans ((h.le_opNorm x₀).trans_eq (by rw [hh1, one_mul]))
  have hx₀_pos : 0 < ‖x₀‖ := by linarith
  set z₀ : E := ‖x₀‖⁻¹ • x₀
  have hz₀1 : ‖z₀‖ = 1 := by
    dsimp [z₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx₀_pos.le),
      inv_mul_cancel₀ hx₀_pos.ne']
  have hhz₀_eq : h z₀ = h x₀ / ‖x₀‖ := by dsimp [z₀]; rw [map_smul, smul_eq_mul, inv_mul_eq_div]
  have hhz₀_le1 : h z₀ ≤ 1 := (hhz₀_eq ▸ div_le_one hx₀_pos).mpr hx₀_ge_h
  have h1_sub_hz₀ : 1 - h z₀ ≤ 4 * η := by
    rw [hhz₀_eq, one_sub_div hx₀_pos.ne', div_le_iff₀ hx₀_pos]
    nlinarith
  have hhz₀_34 : 3 / 4 ≤ h z₀ := by linarith
  have hgap_r : g₀ ≤ h z₀ - r₀ / ‖x₀‖ := by
    refine (min_le_right _ _).trans ?_
    rw [hhz₀_eq, ← sub_div]
    exact (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ η / 2) hx₀_pos (by linarith)).trans
      (div_le_div_of_nonneg_right (by linarith) hx₀_pos.le)
  set α₀ : ℝ := max (r₀ / ‖x₀‖) (h z₀ * (1 - η))
  set α' : ℝ := (α₀ + h z₀) / 2
  have hα₀_lt : α₀ < h z₀ := max_lt (by linarith) (by nlinarith)
  have hα'_pos : 0 < α' := by
    have : 0 < r₀ / ‖x₀‖ := div_pos hr₀_pos hx₀_pos
    have : r₀ / ‖x₀‖ ≤ α₀ := le_max_left _ _
    dsimp [α']; linarith
  have hgap_α' : 2 * δ ≤ h z₀ - α' := by
    have h1 : α₀ ≤ h z₀ - g₀ / 2 := max_le (by linarith) (by
      have : g₀ ≤ η := min_le_left _ _; nlinarith)
    dsimp [α', δ]; linarith
  have hα'_lt1 : α' < 1 := by linarith
  have hf_mem : f ∈ weakStarUnitBallSlice E z₀ α' := by
    refine mem_weakStarUnitBallSlice_iff.mpr ⟨hf_le1, ?_⟩
    have hfh : f z₀ = ‖f‖ * h z₀ := by
      dsimp [h]; simp only [smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hf_pos.ne', one_mul]
    nlinarith
  have hdiam_lt : diam (weakStarUnitBallSlice E z₀ α') < ε := by
    have hα'_gt_r : r₀ / ‖x₀‖ < α' :=
      (le_max_left (r₀ / ‖x₀‖) (h z₀ * (1 - η))).trans_lt (by dsimp [α']; linarith)
    have hα'_gt_h : h z₀ * (1 - η) < α' :=
      (le_max_right (r₀ / ‖x₀‖) (h z₀ * (1 - η))).trans_lt (by dsimp [α']; linarith)
    refine (diam_le_of_forall_dist_le (by positivity : 0 ≤ 28 * η) fun g₁ hg₁ g₂ hg₂ ↦ ?_
      ).trans_lt (by linarith [min_le_right (1 / 16) (ε / 29)])
    rw [dist_eq_norm, show g₁ - g₂ = (g₁ - h) - (g₂ - h) by abel]
    exact (norm_sub_le _ _).trans (by
      linarith [norm_sub_le_of_mem_weakStarSlice hη_pos hη_16 hh1 hx₀_pos rfl hz₀1 h1_sub_hz₀
        hA_sub hα'_gt_r hα'_gt_h hg₁,
        norm_sub_le_of_mem_weakStarSlice hη_pos hη_16 hh1 hx₀_pos rfl hz₀1 h1_sub_hz₀
          hA_sub hα'_gt_r hα'_gt_h hg₂])
  exact hno_slice ⟨z₀, α', hz₀1, hα'_pos, hα'_lt1, hf_mem, hdiam_lt⟩

/-- **Four-way Banach-space equivalence for H-UMIP and uniform dual convexity** (holding in all
dimensions, without `2 ≤ Module.rank ℝ E`):
1. Exclusion-set shrinkage: `∀ ε > 0, ∃ δ > 0, ∀ f ∈ F_ε, ‖f‖ ≤ 1 - δ`;
2. `UniformConvexSpace (StrongDual ℝ E)`;
3. `IsUniformlyWeakStarDentingSlice E`;
4. `HasHyperplaneUniformMazurIntersectionProperty E`. -/
theorem hyperplaneUMIP_tfae [CompleteSpace E] :
    [ ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ weakStarSliceExclusionSet E ε, ‖f‖ ≤ 1 - δ,
      UniformConvexSpace (StrongDual ℝ E),
      IsUniformlyWeakStarDentingSlice E,
      HasHyperplaneUniformMazurIntersectionProperty E ].TFAE := by
  tfae_have 1 → 2 := by
    intro h1
    refine ⟨fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hF⟩ := h1 (ε / 2) (half_pos hε)
    refine ⟨2 * δ, by positivity, fun f hf g hg hfg ↦ ?_⟩
    linarith [le_one_sub_norm_add_div_two_of_exclusion hF hf hg hfg]
  tfae_have 2 → 3 := fun _ ↦
    isUniformlyWeakStarDentingSlice_of_uniformConvexSpace_strongDual (E := E)
  tfae_have 3 → 4 := hasHyperplaneUMIP_of_isUniformlyWeakStarDentingSlice
  tfae_have 4 → 1 := fun h4 ε hε ↦ exclusion_of_hasHyperplaneUMIP h4 hε
  tfae_finish

/-- **Five-way Banach-space equivalence for uniform weak-star denting and H-UMIP** on a real
Banach space `E` of dimension at least `2`:
1. `IsUniformlyWeakStarDenting E`;
2. Exclusion-set shrinkage: `∀ ε > 0, ∃ δ > 0, ∀ f ∈ weakStarSliceExclusionSet E ε, ‖f‖ ≤ 1 - δ`;
3. `UniformConvexSpace (StrongDual ℝ E)`;
4. `IsUniformlyWeakStarDentingSlice E`;
5. `HasHyperplaneUniformMazurIntersectionProperty E`. -/
theorem isUniformlyWeakStarDenting_tfae_of_two_le_rank [CompleteSpace E]
    (hrank : 2 ≤ Module.rank ℝ E) :
    [ IsUniformlyWeakStarDenting E,
      ∀ ε > 0, ∃ δ : ℝ, 0 < δ ∧ ∀ f ∈ weakStarSliceExclusionSet E ε, ‖f‖ ≤ 1 - δ,
      UniformConvexSpace (StrongDual ℝ E),
      IsUniformlyWeakStarDentingSlice E,
      HasHyperplaneUniformMazurIntersectionProperty E ].TFAE := by
  have h4 := hyperplaneUMIP_tfae (E := E)
  tfae_have 1 → 2 := by
    intro h1 ε hε
    set t₁ : ℝ := min ε (1 / 2)
    have ht₁_pos : 0 < t₁ := lt_min hε (by norm_num)
    have hmul : IsUniformlyWeakStarDenting E ↔
        ∀ t : ℝ, 0 < t → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ f : StrongDual ℝ E, ‖f‖ = 1 →
          ∃ x : E, ‖x‖ = 1 ∧ diam (weakStarUnitBallSlice E x (f x * (1 - δ))) < t :=
      (isUniformlyWeakStarDenting_tfae hrank).out 3 2
    obtain ⟨δ, hδ0, hδ1, hslice⟩ := hmul.mp h1 t₁ ht₁_pos
    refine ⟨δ, hδ0, fun f hfF ↦ ?_⟩
    by_contra! hfnorm
    obtain ⟨hf_le1, hno_slice⟩ := mem_weakStarSliceExclusionSet_iff.mp hfF
    have hf_pos : 0 < ‖f‖ := by linarith
    set g : StrongDual ℝ E := ‖f‖⁻¹ • f
    have hg1 : ‖g‖ = 1 := by
      dsimp [g]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le),
        inv_mul_cancel₀ hf_pos.ne']
    obtain ⟨x, hx, hdiam⟩ := hslice g hg1
    have hgx_pos : 0 < g x := by
      by_contra! hnonpos
      exact not_diam_weakStarUnitBallSlice_lt_of_nonpos hx
        (mul_nonpos_of_nonpos_of_nonneg hnonpos (sub_pos.mpr hδ1).le)
        ht₁_pos (min_le_right _ _) hdiam
    have hgx_le1 : g x ≤ 1 :=
      (le_abs_self _).trans ((g.le_opNorm x).trans_eq (by rw [hg1, hx, mul_one]))
    set α : ℝ := g x * (1 - δ)
    have hfx_eq : f x = ‖f‖ * g x := by
      dsimp [g]; simp only [smul_apply, smul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hf_pos.ne', one_mul]
    exact hno_slice ⟨x, α, hx, mul_pos hgx_pos (sub_pos.mpr hδ1), by dsimp [α]; nlinarith,
      mem_weakStarUnitBallSlice_iff.mpr ⟨hf_le1, by nlinarith⟩, hdiam.trans_le (min_le_left _ _)⟩
  tfae_have 2 → 3 := (h4.out 1 2).mp
  tfae_have 3 → 4 := (h4.out 2 3).mp
  tfae_have 4 → 5 := (h4.out 3 4).mp
  tfae_have 5 → 4 := (h4.out 4 3).mp
  tfae_have 4 → 1 := by
    rw [isUniformlyWeakStarDenting_def]
    intro hslice t ht0 _
    have : Nontrivial E := nontrivial_of_two_le_rank hrank
    obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one (E := E)
    obtain ⟨γ, _, hγ1, hη_pos, hwiden⟩ :=
      isUniformlyWeakStarDentingSlice_widen hslice (by positivity : 0 < t / 5)
        (by norm_num : (1 : ℝ) ≤ 2)
    set η : ℝ := 1 - 2 * (1 - γ)
    have hη_lt_γ : η < γ := by dsimp [η]; linarith
    rw [dualDentingModulus_def]
    refine (lt_min (div_pos (sub_pos.mpr hγ1) hη_pos) (by positivity : 0 < t / 20)).trans_le ?_
    refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨x, hx, hfx, hdiam⟩ := hwiden f hf
    have hle := (le_dualDentingModulusAtVec_of_diam_weakStarUnitBallSlice_lt hrank hη_pos
      (mem_weakStarUnitBallSlice_iff.mpr ⟨hf.le, hη_lt_γ.trans hfx⟩) hdiam).2
    have hgap : (1 - γ) / η ≤ (f x - η) / η :=
      div_le_div_of_nonneg_right (by dsimp [η]; linarith) hη_pos.le
    exact (min_le_min_right _ hgap).trans
      (hle.trans (dualDentingModulusAt_def f t ▸
        le_csSup (dualDentingModulusAt_bddAbove f ht0.le hf.le) ⟨x, hx, rfl⟩))
  tfae_finish

/-- On a real Banach space of dimension at least `2`, `IsUniformlyWeakStarDenting E` holds if and
only if `StrongDual ℝ E` is uniformly convex. -/
theorem isUniformlyWeakStarDenting_iff_uniformConvexSpace_strongDual [CompleteSpace E]
    (hrank : 2 ≤ Module.rank ℝ E) :
    IsUniformlyWeakStarDenting E ↔ UniformConvexSpace (StrongDual ℝ E) :=
  (isUniformlyWeakStarDenting_tfae_of_two_le_rank hrank).out 1 3

/-- A real Banach space `E` has the hyperplane uniform Mazur intersection property if and only if
`StrongDual ℝ E` is uniformly convex. -/
theorem hasHyperplaneUniformMazurIntersectionProperty_iff_uniformConvexSpace_strongDual
    [CompleteSpace E] :
    HasHyperplaneUniformMazurIntersectionProperty E ↔ UniformConvexSpace (StrongDual ℝ E) :=
  (hyperplaneUMIP_tfae (E := E)).out 4 2

end HyperplaneUMIP

/-! ### Quantitative Bounds Between Dual Denting and Convexity Moduli -/

section ModulusBounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any real normed space `E` and `0 < t < 2`, the dual denting modulus at `t / 4` is bounded
above by the unit-sphere modulus of convexity of `StrongDual ℝ E` at `t`. -/
theorem dualDentingModulus_div_four_le_sphereModulusOfConvexity {t : ℝ} (ht0 : 0 < t)
    (ht2 : t < 2) :
    dualDentingModulus E (t / 4) ≤ sphereModulusOfConvexity (StrongDual ℝ E) t := by
  set d : ℝ := dualDentingModulus E (t / 4)
  rcases eq_or_lt_of_le (dualDentingModulus_nonneg (E := E) (t / 4)) with hd0 | hd_pos
  · change 0 = d at hd0
    rw [← hd0]
    exact (TauCeti.modulusOfConvexity_nonneg (StrongDual ℝ E) t).trans
      (modulusOfConvexity_le_sphereModulusOfConvexity t)
  · have : Nontrivial E := by
      by_contra hnt
      have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
      have : d = 0 := by simp [d]
      linarith
    refine le_of_forall_lt_imp_le_of_dense fun r hrd ↦ ?_
    rcases le_or_gt r 0 with hr0 | hr_pos
    · exact hr0.trans ((TauCeti.modulusOfConvexity_nonneg (StrongDual ℝ E) t).trans
        (modulusOfConvexity_le_sphereModulusOfConvexity t))
    · have hd_le : d ≤ 1 / 8 :=
        (dualDentingModulus_le_div_four (E := E) (by positivity : 0 ≤ t / 4)).trans (by linarith)
      have hexcl : ∀ h ∈ weakStarSliceExclusionSet E (t / 2), ‖h‖ ≤ 1 - r := by
        intro h hhF
        by_contra! hh_gt
        obtain ⟨hh_le1, hno_slice⟩ := mem_weakStarSliceExclusionSet_iff.mp hhF
        have hh_pos : 0 < ‖h‖ := by linarith
        set f : StrongDual ℝ E := ‖h‖⁻¹ • h
        have hf1 : ‖f‖ = 1 := by
          dsimp [f]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le),
            inv_mul_cancel₀ hh_pos.ne']
        have hdf : r < dualDentingModulusAt f (t / 4) := by
          refine hrd.trans_le ?_
          rw [show d = sInf {v : ℝ | ∃ g : StrongDual ℝ E, ‖g‖ = 1 ∧
            v = dualDentingModulusAt g (t / 4)} from dualDentingModulus_def E (t / 4)]
          exact csInf_le ⟨0, fun _ ⟨_, hg, hrg⟩ ↦ hrg ▸ dualDentingModulusAt_nonneg hg (t / 4)⟩
            ⟨f, hf1, rfl⟩
        obtain ⟨x, hx, hfx, hs⟩ := exists_norm_one_pos_of_lt_dualDentingModulusAt hf1
          (by positivity) (by linarith) hr_pos.le hdf
        obtain ⟨hs_le, _, hdiam⟩ := diam_weakStarUnitBallSlice_lt_of_dualDentingModulusAtVec_pos
          hx hf1 (by positivity) (by linarith) hfx (hr_pos.trans hs)
        set s : ℝ := dualDentingModulusAtVec f x (t / 4)
        have hfx_le1 : f x ≤ 1 :=
          (le_abs_self _).trans ((f.le_opNorm x).trans_eq (by rw [hf1, hx, mul_one]))
        have hs_lt1 : s < 1 := hs_le.trans_lt (by linarith)
        have hhx : h x = ‖h‖ * f x := by
          dsimp [f]; simp only [smul_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul]
        exact hno_slice ⟨x, f x * (1 - s), hx, mul_pos hfx (by linarith), by nlinarith,
          mem_weakStarUnitBallSlice_iff.mpr ⟨hh_le1, by nlinarith⟩, hdiam.trans_eq (by ring)⟩
      exact le_sphereModulusOfConvexity_iff.mpr ⟨by linarith,
        fun f g hf hg hfg ↦ le_one_sub_norm_add_div_two_of_exclusion hexcl hf hg hfg⟩

/-- On any real normed space `E` and `0 < t < 2`, the dual denting modulus at `t / 4` is bounded
above by the closed-ball modulus of convexity `TauCeti.modulusOfConvexity (StrongDual ℝ E) t`. -/
theorem dualDentingModulus_div_four_le_modulusOfConvexity {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    dualDentingModulus E (t / 4) ≤ TauCeti.modulusOfConvexity (StrongDual ℝ E) t := by
  by_cases hrank : 2 ≤ Module.rank ℝ E
  · rw [← sphereModulusOfConvexity_eq_modulusOfConvexity
      (two_le_rank_strongDual_of_two_le_rank hrank)]
    exact dualDentingModulus_div_four_le_sphereModulusOfConvexity ht0 ht2
  · rw [dualDentingModulus_eq_zero_of_not_two_le_rank hrank (by positivity)]
    exact TauCeti.modulusOfConvexity_nonneg (StrongDual ℝ E) t

/-- On a real Banach space `E` satisfying `IsUniformlyWeakStarDenting E`, the closed-ball modulus
of convexity `TauCeti.modulusOfConvexity (StrongDual ℝ E) (t / 20)` is bounded above by
`dualDentingModulus E t` for every `0 < t < 2`. -/
theorem modulusOfConvexity_div_twenty_le_dualDentingModulus [CompleteSpace E]
    (hdent : IsUniformlyWeakStarDenting E) {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    TauCeti.modulusOfConvexity (StrongDual ℝ E) (t / 20) ≤ dualDentingModulus E t := by
  have hrank : 2 ≤ Module.rank ℝ E := two_le_rank_of_isUniformlyWeakStarDenting hdent
  have : Nontrivial E := nontrivial_of_two_le_rank hrank
  have : Nontrivial (StrongDual ℝ E) :=
    nontrivial_of_two_le_rank (two_le_rank_strongDual_of_two_le_rank hrank)
  have huc : UniformConvexSpace (StrongDual ℝ E) :=
    (isUniformlyWeakStarDenting_iff_uniformConvexSpace_strongDual hrank).mp hdent
  have hsurj : Function.Surjective (inclusionInDoubleDual ℝ E) :=
    TauCeti.surjective_inclusionInDoubleDual_of_strongDual
      (TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace (E := StrongDual ℝ E))
  set δ : ℝ := TauCeti.modulusOfConvexity (StrongDual ℝ E) (t / 20)
  have hδ_pos : 0 < δ := TauCeti.modulusOfConvexity_pos (StrongDual ℝ E) (by positivity)
  have hδ_le : δ ≤ t / 40 := by
    have := modulusOfConvexity_le_half (E := StrongDual ℝ E) (by positivity : 0 ≤ t / 20)
    linarith
  obtain ⟨f₀, hf₀⟩ := exists_strongDual_norm_eq_one (E := E)
  rw [dualDentingModulus_def]
  refine le_csInf ⟨_, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨Φ, hΦ⟩ := unitSupportSet_nonempty hf
  rw [mem_unitSupportSet_iff] at hΦ
  obtain ⟨x, hxΦ⟩ := hsurj Φ
  have hx1 : ‖x‖ = 1 := by
    rw [← (inclusionInDoubleDualLi ℝ (E := E)).norm_map x]
    exact hxΦ.symm ▸ hΦ.1
  have hfx1 : f x = 1 := by change inclusionInDoubleDual ℝ E x f = 1; rw [hxΦ, hΦ.2]
  have hf_supp : f ∈ unitSupportSet E x := mem_unitSupportSet_iff.mpr ⟨hf, hfx1⟩
  set α : ℝ := 1 - δ
  have hα0 : 0 < α := by dsimp [α]; linarith
  have hdiam_2δ := diam_weakStarUnitBallSlice_lt_of_modulusOfConvexity huc hx1 hf_supp
    (by positivity : 0 < t / 10)
  rw [show (t / 10) / 2 = t / 20 by ring] at hdiam_2δ
  have hdiam_α : diam (weakStarUnitBallSlice E x α) < t / 5 :=
    ((diam_mono (weakStarUnitBallSlice_mono x (by dsimp [α]; linarith : 1 - 2 * δ ≤ α))
      (isBounded_weakStarUnitBallSlice x _)).trans_lt hdiam_2δ).trans (by linarith)
  have hle := (le_dualDentingModulusAtVec_of_diam_weakStarUnitBallSlice_lt hrank hα0
    (mem_weakStarUnitBallSlice_iff.mpr ⟨hf.le, by linarith⟩) hdiam_α).2
  rw [hfx1, show 1 - α = δ by dsimp [α]; ring] at hle
  have hδ_min : δ ≤ min (δ / α) (t / 20) := le_min
    ((le_div_iff₀ hα0).mpr (by dsimp [α]; nlinarith)) (by linarith)
  exact (hδ_min.trans hle).trans
    (dualDentingModulusAt_def f t ▸ le_csSup (dualDentingModulusAt_bddAbove f ht0.le hf.le)
      ⟨x, hx1, rfl⟩)

/-- On a real Banach space `E` satisfying `IsUniformlyWeakStarDenting E`, the unit-sphere modulus
of convexity `sphereModulusOfConvexity (StrongDual ℝ E) (t / 20)` is bounded above by
`dualDentingModulus E t` for every `0 < t < 2`. -/
theorem sphereModulusOfConvexity_div_twenty_le_dualDentingModulus [CompleteSpace E]
    (hdent : IsUniformlyWeakStarDenting E) {t : ℝ} (ht0 : 0 < t) (ht2 : t < 2) :
    sphereModulusOfConvexity (StrongDual ℝ E) (t / 20) ≤ dualDentingModulus E t := by
  rw [sphereModulusOfConvexity_eq_modulusOfConvexity
    (two_le_rank_strongDual_of_two_le_rank (two_le_rank_of_isUniformlyWeakStarDenting hdent))]
  exact modulusOfConvexity_div_twenty_le_dualDentingModulus hdent ht0 ht2

end ModulusBounds

end Papers.arxiv_2404_11970

end
